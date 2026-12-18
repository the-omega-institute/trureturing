/- GID: D5/S3/Quantum/AURICOmega/Products/TwoCellReading
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Products/TwoCellReading
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Joint readings of two unit-quaternion cells: flips, least value, zeros, reading one. -/

import D5.S3.Quantum.AURICOmega.QuaternionComparisonModel

/-! Joint readings of two unit-quaternion cells.

A configuration of two cells is a pair `x = (x₁, x₂)` of unit quaternions. With the single-cell
readings `kₐ = (1 + ⟪xₐ, yₐ⟫) / 2` of the unit-quaternion model, the joint reading with parameter
`ε` is `k₁ k₂ + ε (1 - k₁) (1 - k₂)`. In terms of the overlaps `nₐ = ⟪xₐ, yₐ⟫` it equals
`(1 + ε) / 4 + (1 - ε) / 4 (n₁ + n₂) + (1 + ε) / 4 n₁ n₂`.

The reading of a configuration with itself is one and the reading is symmetric. Flipping both
cells gives the reading `ε`, flipping one cell gives zero, and the least value of the reading is
`min 0 ε`. For `ε > 0` the configurations with reading zero against a given configuration are the
two obtained by flipping one cell; for `ε < 1` only the configuration itself has reading one. For
`ε = 1` the configurations with reading one against a given configuration are the configuration
itself and its joint flip. -/

open scoped InnerProductSpace Quaternion

noncomputable section

namespace D5.S3.Quantum.AURICOmega.Products.TwoCellReading

open D5.S3.Quantum.AURICOmega.QuaternionComparisonModel

/-- The joint reading of two unit-quaternion cells with parameter `ε`:
`k₁ k₂ + ε (1 - k₁) (1 - k₂)`, where `kₐ` is the single-cell reading in cell `a`. -/
def reading (ε : ℝ) (x y : unitary ℍ[ℝ] × unitary ℍ[ℝ]) : ℝ :=
  quaternionModel.kappa x.1 y.1 * quaternionModel.kappa x.2 y.2 +
    ε * ((1 - quaternionModel.kappa x.1 y.1) * (1 - quaternionModel.kappa x.2 y.2))

/-- The single-cell reading of the unit-quaternion model. -/
private theorem kappa_def (a b : unitary ℍ[ℝ]) :
    quaternionModel.kappa a b = (1 + ⟪(a : ℍ[ℝ]), (b : ℍ[ℝ])⟫_ℝ) / 2 :=
  rfl

/-- The single-cell reading is at most one. -/
private theorem kappa_le_one (a b : unitary ℍ[ℝ]) : quaternionModel.kappa a b ≤ 1 := by
  rw [kappa_def]
  linarith [real_inner_le_one_of_norm_eq_one (CStarRing.norm_coe_unitary a)
    (CStarRing.norm_coe_unitary b)]

/-- The joint reading in terms of the overlaps `nₐ = ⟪xₐ, yₐ⟫`:
`(1 + ε) / 4 + (1 - ε) / 4 (n₁ + n₂) + (1 + ε) / 4 n₁ n₂`. -/
theorem reading_eq_inner (ε : ℝ) (x y : unitary ℍ[ℝ] × unitary ℍ[ℝ]) :
    reading ε x y = (1 + ε) / 4 +
      (1 - ε) / 4 * (⟪(x.1 : ℍ[ℝ]), (y.1 : ℍ[ℝ])⟫_ℝ + ⟪(x.2 : ℍ[ℝ]), (y.2 : ℍ[ℝ])⟫_ℝ) +
      (1 + ε) / 4 * (⟪(x.1 : ℍ[ℝ]), (y.1 : ℍ[ℝ])⟫_ℝ * ⟪(x.2 : ℍ[ℝ]), (y.2 : ℍ[ℝ])⟫_ℝ) := by
  rw [reading, kappa_def, kappa_def]
  ring

/-- Every configuration has reading one with itself. -/
theorem reading_self (ε : ℝ) (x : unitary ℍ[ℝ] × unitary ℍ[ℝ]) : reading ε x x = 1 := by
  rw [reading, quaternionModel.kappa_self, quaternionModel.kappa_self]
  ring

/-- The joint reading is symmetric. -/
theorem reading_symm (ε : ℝ) (x y : unitary ℍ[ℝ] × unitary ℍ[ℝ]) :
    reading ε x y = reading ε y x := by
  rw [reading, reading, quaternionModel.kappa_symm x.1, quaternionModel.kappa_symm x.2]

/-- Flipping both cells gives the reading `ε`. -/
theorem reading_neg_neg (ε : ℝ) (x : unitary ℍ[ℝ] × unitary ℍ[ℝ]) :
    reading ε x (-x.1, -x.2) = ε := by
  obtain ⟨a, b⟩ := x
  rw [reading_eq_inner]
  simp only [Unitary.coe_neg, inner_neg_right, real_inner_self_eq_norm_sq,
    CStarRing.norm_coe_unitary, one_pow]
  ring

/-- Flipping the first cell alone gives the reading zero. -/
theorem reading_neg_fst (ε : ℝ) (x : unitary ℍ[ℝ] × unitary ℍ[ℝ]) :
    reading ε x (-x.1, x.2) = 0 := by
  obtain ⟨a, b⟩ := x
  rw [reading_eq_inner]
  simp only [Unitary.coe_neg, inner_neg_right, real_inner_self_eq_norm_sq,
    CStarRing.norm_coe_unitary, one_pow]
  ring

/-- Flipping the second cell alone gives the reading zero. -/
theorem reading_neg_snd (ε : ℝ) (x : unitary ℍ[ℝ] × unitary ℍ[ℝ]) :
    reading ε x (x.1, -x.2) = 0 := by
  obtain ⟨a, b⟩ := x
  rw [reading_eq_inner]
  simp only [Unitary.coe_neg, inner_neg_right, real_inner_self_eq_norm_sq,
    CStarRing.norm_coe_unitary, one_pow]
  ring

/-- For every real `ε`, the least value of the joint reading over all pairs of configurations is
`min 0 ε`. -/
theorem reading_isLeast (ε : ℝ) :
    IsLeast (Set.range fun p : (unitary ℍ[ℝ] × unitary ℍ[ℝ]) × (unitary ℍ[ℝ] × unitary ℍ[ℝ]) =>
      reading ε p.1 p.2) (min 0 ε) := by
  have hk := kappa_le_one
  refine ⟨?_, ?_⟩
  · rcases le_total 0 ε with h | h
    · rw [min_eq_left h]
      exact ⟨((1, 1), (-1, 1)), reading_neg_fst ε (1, 1)⟩
    · rw [min_eq_right h]
      exact ⟨((1, 1), (-1, -1)), reading_neg_neg ε (1, 1)⟩
  · rintro _ ⟨⟨x, y⟩, rfl⟩
    have h1 := quaternionModel.kappa_nonneg x.1 y.1
    have h2 := quaternionModel.kappa_nonneg x.2 y.2
    have h1' := hk x.1 y.1
    have h2' := hk x.2 y.2
    change min 0 ε ≤ reading ε x y
    rw [reading]
    rcases le_total 0 ε with h | h
    · rw [min_eq_left h]
      have := mul_nonneg h1 h2
      have := mul_nonneg h (mul_nonneg (sub_nonneg.2 h1') (sub_nonneg.2 h2'))
      linarith
    · rw [min_eq_right h]
      nlinarith [mul_nonneg (neg_nonneg.2 h) h1,
        mul_nonneg (neg_nonneg.2 h) (mul_nonneg h2 (sub_nonneg.2 h1')), mul_nonneg h1 h2]

/-- A single-cell reading vanishes exactly at the antipode. -/
private theorem kappa_eq_zero_iff (a b : unitary ℍ[ℝ]) :
    quaternionModel.kappa a b = 0 ↔ b = -a := by
  have h := inner_eq_neg_one_iff_of_norm_eq_one (𝕜 := ℝ) (CStarRing.norm_coe_unitary a)
    (CStarRing.norm_coe_unitary b)
  rw [kappa_def, Subtype.ext_iff, Unitary.coe_neg, eq_comm (a := (b : ℍ[ℝ])), neg_eq_iff_eq_neg,
    ← h]
  constructor <;> intro h <;> linarith

/-- A unit quaternion differs from its antipode. -/
private theorem ne_neg (a : unitary ℍ[ℝ]) : a ≠ -a := fun h => by
  have h1 := (kappa_eq_zero_iff a a).2 h
  rw [quaternionModel.kappa_self] at h1
  exact one_ne_zero h1

/-- For `ε > 0` the configurations with reading zero against `x` are exactly the two
configurations obtained by flipping one cell, and these two are distinct. -/
theorem reading_zero_set_of_pos {ε : ℝ} (hε : 0 < ε) (x : unitary ℍ[ℝ] × unitary ℍ[ℝ]) :
    {y | reading ε x y = 0} = {(x.1, -x.2), (-x.1, x.2)} ∧
      ((x.1, -x.2) : unitary ℍ[ℝ] × unitary ℍ[ℝ]) ≠ (-x.1, x.2) := by
  have hk := kappa_le_one
  obtain ⟨a, b⟩ := x
  refine ⟨Set.ext fun y => ?_, fun h => ne_neg a (congrArg Prod.fst h)⟩
  obtain ⟨c, d⟩ := y
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    simp only [reading] at h
    have p1 := mul_nonneg (quaternionModel.kappa_nonneg a c) (quaternionModel.kappa_nonneg b d)
    have p2 := mul_nonneg hε.le
      (mul_nonneg (sub_nonneg.2 (hk a c)) (sub_nonneg.2 (hk b d)))
    have e1 : quaternionModel.kappa a c * quaternionModel.kappa b d = 0 := by linarith
    have e2 : (1 - quaternionModel.kappa a c) * (1 - quaternionModel.kappa b d) = 0 :=
      (mul_eq_zero.1 (by linarith : ε * ((1 - quaternionModel.kappa a c) *
        (1 - quaternionModel.kappa b d)) = 0)).resolve_left hε.ne'
    rcases mul_eq_zero.1 e1 with f1 | f1 <;> rcases mul_eq_zero.1 e2 with f2 | f2
    · linarith
    · exact Or.inr ⟨(kappa_eq_zero_iff a c).1 f1,
        ((quaternionModel.kappa_eq_one_iff b d).1 (by linarith)).symm⟩
    · exact Or.inl ⟨((quaternionModel.kappa_eq_one_iff a c).1 (by linarith)).symm,
        (kappa_eq_zero_iff b d).1 f1⟩
    · linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact reading_neg_snd ε _
    · exact reading_neg_fst ε _

/-- For `ε < 1` the only configuration with reading one against `x` is `x` itself. -/
theorem reading_eq_one_iff_of_lt_one {ε : ℝ} (hε : ε < 1)
    (x y : unitary ℍ[ℝ] × unitary ℍ[ℝ]) : reading ε x y = 1 ↔ y = x := by
  have hk := kappa_le_one
  have key : ∀ k₁ k₂ : ℝ, 0 ≤ k₁ → k₁ ≤ 1 → 0 ≤ k₂ → k₂ ≤ 1 →
      k₁ * k₂ + ε * ((1 - k₁) * (1 - k₂)) = 1 → k₁ = 1 ∧ k₂ = 1 := by
    intro k₁ k₂ h₁ h₁' h₂ h₂' h
    have q₁ := mul_nonneg (sub_nonneg.2 hε.le) (mul_nonneg (sub_nonneg.2 h₁') (sub_nonneg.2 h₂'))
    have q₂ := mul_nonneg h₁ (sub_nonneg.2 h₂')
    have q₃ := mul_nonneg h₂ (sub_nonneg.2 h₁')
    have hsum : (1 - ε) * ((1 - k₁) * (1 - k₂)) + k₁ * (1 - k₂) + k₂ * (1 - k₁) = 0 := by
      linear_combination -h
    have r₂ : k₁ * (1 - k₂) = 0 := by linarith
    have r₃ : k₂ * (1 - k₁) = 0 := by linarith
    have e : k₁ = k₂ := by linear_combination r₂ - r₃
    have r₁ : (1 - k₁) * (1 - k₂) = 0 :=
      (mul_eq_zero.1 (by linarith : (1 - ε) * ((1 - k₁) * (1 - k₂)) = 0)).resolve_left
        (sub_pos.2 hε).ne'
    rw [← e, mul_self_eq_zero, sub_eq_zero] at r₁
    exact ⟨r₁.symm, by rw [← e]; exact r₁.symm⟩
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := key _ _ (quaternionModel.kappa_nonneg x.1 y.1) (hk x.1 y.1)
      (quaternionModel.kappa_nonneg x.2 y.2) (hk x.2 y.2) h
    exact Prod.ext ((quaternionModel.kappa_eq_one_iff _ _).1 h₁).symm
      ((quaternionModel.kappa_eq_one_iff _ _).1 h₂).symm
  · rintro rfl
    exact reading_self ε y

/-- For `ε = 1` the configurations with reading one against `x` are `x` and its joint flip. -/
theorem reading_one_eq_one_iff (x y : unitary ℍ[ℝ] × unitary ℍ[ℝ]) :
    reading 1 x y = 1 ↔ y = x ∨ y = (-x.1, -x.2) := by
  have key : ∀ n₁ n₂ : ℝ, -1 ≤ n₁ → n₁ ≤ 1 → -1 ≤ n₂ → n₂ ≤ 1 → n₁ * n₂ = 1 →
      (n₁ = 1 ∧ n₂ = 1) ∨ (n₁ = -1 ∧ n₂ = -1) := by
    intro n₁ n₂ h₁ h₁' h₂ h₂' h
    have s₁ : n₁ ^ 2 ≤ 1 := by nlinarith
    have s₂ : n₂ ^ 2 ≤ 1 := by nlinarith
    have hs : (n₁ - n₂) ^ 2 = 0 := by nlinarith [sq_nonneg (n₁ - n₂)]
    have e : n₁ = n₂ := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hs)
    rw [← e] at h
    have hf : (n₁ - 1) * (n₁ + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 hf with f | f
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  constructor
  · intro h
    rw [reading_eq_inner] at h
    dsimp only at h
    have hn : ⟪(a : ℍ[ℝ]), (c : ℍ[ℝ])⟫_ℝ * ⟪(b : ℍ[ℝ]), (d : ℍ[ℝ])⟫_ℝ = 1 := by
      linear_combination 2 * h
    have na := CStarRing.norm_coe_unitary a
    have nb := CStarRing.norm_coe_unitary b
    have nc := CStarRing.norm_coe_unitary c
    have nd := CStarRing.norm_coe_unitary d
    rcases key _ _ (neg_one_le_real_inner_of_norm_eq_one na nc)
      (real_inner_le_one_of_norm_eq_one na nc) (neg_one_le_real_inner_of_norm_eq_one nb nd)
      (real_inner_le_one_of_norm_eq_one nb nd) hn with ⟨f₁, f₂⟩ | ⟨f₁, f₂⟩
    · exact Or.inl (Prod.ext (Subtype.ext ((inner_eq_one_iff_of_norm_eq_one na nc).1 f₁).symm)
        (Subtype.ext ((inner_eq_one_iff_of_norm_eq_one nb nd).1 f₂).symm))
    · refine Or.inr (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) <;> rw [Unitary.coe_neg]
      · exact (neg_eq_iff_eq_neg.2 ((inner_eq_neg_one_iff_of_norm_eq_one na nc).1 f₁)).symm
      · exact (neg_eq_iff_eq_neg.2 ((inner_eq_neg_one_iff_of_norm_eq_one nb nd).1 f₂)).symm
  · rintro (h | h) <;> rw [h]
    · exact reading_self 1 (a, b)
    · exact reading_neg_neg 1 (a, b)

end D5.S3.Quantum.AURICOmega.Products.TwoCellReading
