namespace ScaleGammaSpectralDraft

open D5.S3.Weil.Mertens.IntegratedExplicit (mangoldtRamp)
open scoped BigOperators

/-- A finite Gamma arithmetic observation with a strict power cutoff
at every fixed positive parameter. -/
def dyadicGammaPowerArithmetic (a : ℝ) (j : ℕ) : ℝ :=
  let u := (j : ℝ) * Real.log 2
  let v₀ := unconditionalCutoffExponent a * u
  let N := ⌊Real.exp (u - v₀)⌋₊ + 1
  (∑ n ∈ Finset.range N, ∫ v : ℝ in Ioi v₀,
    density a u v * mangoldtRamp n (Real.exp (u - v))) +
  (∫ v : ℝ in Ioi v₀, density a u v *
    ((1 + Real.eulerMascheroniConstant - (u - v)) * Real.exp (u - v)))

theorem dyadicGammaPowerArithmetic_support_scale (a : ℝ) (j : ℕ) :
    Real.exp ((j : ℝ) * Real.log 2 -
        unconditionalCutoffExponent a * ((j : ℝ) * Real.log 2)) =
      (2 ^ j : ℝ) ^ (1 - unconditionalCutoffExponent a) := by
  rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
  congr 1
  ring

/-- RH is equivalent to the signed cofinal-window bound for the concrete
finite observable with the strictly smaller arithmetic cutoff. -/
theorem rh_iff_cofinal_power_cutoff_dyadic_gamma_arithmetic {ε b : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hb : 1 < b) :
    RiemannHypothesis ↔ ∃ C : ℝ, 0 ≤ C ∧
      ∀ J₀ : ℕ, ∃ J : ℕ, J₀ ≤ J ∧ ∀ j : ℕ, J ≤ j → (j : ℝ) ≤ b * (J : ℝ) →
      ε * dyadicGammaPowerArithmetic (gammaParameterAt fastGammaParameterEnumeration j) j ≤
        C * Real.exp (criticalExponent (gammaParameterAt fastGammaParameterEnumeration j) *
          ((j : ℝ) * Real.log 2)) := by
  obtain ⟨B, hB, hbound⟩ := gamma_ramp_unconditional_power_cutoff
  have hd (j : ℕ) (hj : 0 < j) :
      let a := gammaParameterAt fastGammaParameterEnumeration j
      |dyadicGammaArithmetic a j - dyadicGammaPowerArithmetic a j| ≤ B := by
    dsimp only
    let a := gammaParameterAt fastGammaParameterEnumeration j
    let u := (j : ℝ) * Real.log 2
    let d := unconditionalCutoffExponent a
    have ha : 0 < a := (fastGammaParameterEnumeration (DyadicSquareBlockDraft.parameterIndex j)).2.1
    have hu : 0 < u := mul_pos (Nat.cast_pos.mpr hj) (Real.log_pos (by norm_num))
    have hv₀ : 0 ≤ d * u := mul_nonneg (unconditionalCutoffExponent_pos a).le hu.le
    change |dyadicGammaArithmetic a j - dyadicGammaPowerArithmetic a j| ≤ B
    rw [dyadicGammaArithmetic_eq ha hj]
    have hprefix := gamma_ramp_finite_prefix ha hu hv₀
    change (∫ v in Ioi (d * u), density a u v *
      D5.S3.Arith.Robin.CompleteMertensPeak.U (Real.exp (u - v))) =
        dyadicGammaPowerArithmetic a j at hprefix
    rw [← hprefix]
    exact hbound ha hu
  have hUp (x y : ℝ) (h : |x - y| ≤ B) : ε * y ≤ ε * x + B := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp h
    rcases hε with rfl | rfl <;> linarith only [hlo, hhi]
  have hDown (x y : ℝ) (h : |x - y| ≤ B) : ε * x ≤ ε * y + B := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp h
    rcases hε with rfl | rfl <;> linarith only [hlo, hhi]
  rw [rh_iff_cofinal_computable_dyadic_gamma_arithmetic hε hb]
  constructor <;> rintro ⟨C, hC, hwin⟩
  all_goals
    refine ⟨C + B, add_nonneg hC hB, fun J₀ => ?_⟩
    obtain ⟨J, hJ, h⟩ := hwin (max J₀ 1)
    refine ⟨J, (le_max_left _ _).trans hJ, ?_⟩
    intro j hj hUpper
    have hjpos : 0 < j := Nat.zero_lt_one.trans_le ((le_max_right _ _).trans (hJ.trans hj))
    let a := gammaParameterAt fastGammaParameterEnumeration j
    have ha : 0 < a := (fastGammaParameterEnumeration (DyadicSquareBlockDraft.parameterIndex j)).2.1
    have haMax : a ≤ 1 / 8 := (fastGammaParameterEnumeration (DyadicSquareBlockDraft.parameterIndex j)).2.2
    let E := Real.exp (criticalExponent a * ((j : ℝ) * Real.log 2))
    have hE : 1 ≤ E :=
      Real.one_le_exp_iff.mpr (mul_nonneg (criticalExponent_pos ha haMax).le
        (mul_nonneg (Nat.cast_nonneg _) (Real.log_pos (by norm_num)).le))
    have hsource := h j hj hUpper
    have hdist := hd j hjpos
    have hshift : C * E + B ≤ (C + B) * E := by
      rw [add_mul]
      exact add_le_add_right (le_mul_of_one_le_right hB hE) _
  · exact (hUp _ _ hdist).trans ((add_le_add_left hsource B).trans hshift)
  · exact (hDown _ _ hdist).trans ((add_le_add_left hsource B).trans hshift)

end ScaleGammaSpectralDraft
