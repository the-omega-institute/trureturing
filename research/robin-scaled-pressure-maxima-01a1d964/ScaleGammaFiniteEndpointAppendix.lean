namespace ScaleGammaSpectralDraft

open Filter D5.S3.Weil.Mertens.IntegratedExplicit
open scoped BigOperators

/-- The finite arithmetic observable consists of the first dyadic Mangoldt
ramps and the explicit elementary centering integral. -/
def dyadicGammaArithmetic (a : ℝ) (j : ℕ) : ℝ :=
  let t := (j : ℝ) * Real.log 2
  (∑ n ∈ Finset.range (2 ^ j + 1), ∫ v : ℝ in Ioi 0,
    density a t v * mangoldtRamp n (Real.exp (t - v))) +
  (∫ v : ℝ in Ioi 0, density a t v *
    ((1 + Real.eulerMascheroniConstant - (t - v)) * Real.exp (t - v)))

theorem dyadicGammaArithmetic_eq {a : ℝ} (ha : 0 < a) {j : ℕ} (hj : 0 < j) :
    dyadicGammaArithmetic a j = (gammaRampAverage a ((j : ℝ) * Real.log 2)).re := by
  let t := (j : ℝ) * Real.log 2
  have ht : 0 < t := mul_pos (Nat.cast_pos.mpr hj) (Real.log_pos (by norm_num))
  have hcalc := gamma_ramp_finite_prefix ha ht (v₀ := 0) le_rfl
  dsimp only at hcalc
  rw [sub_zero] at hcalc
  have he : Real.exp t = ((2 ^ j : ℕ) : ℝ) := by
    rw [show t = (j : ℝ) * Real.log 2 from rfl, Real.exp_nat_mul, Real.exp_log (by norm_num)]
    norm_cast
  rw [he, Nat.floor_natCast] at hcalc
  unfold gammaRampAverage
  simp only [← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re]
  exact hcalc.symm

/-- The finite causal Robin observable on the interleaved exact dyadic
lattice characterizes RH via one-sided cofinal power-window bounds. -/
theorem rh_iff_cofinal_finite_dyadic_gamma_arithmetic (q : ℕ → GammaParameter)
    (hEnum : Function.Surjective q) {ε b : ℝ}
    (hε : ε = 1 ∨ ε = -1) (hb : 1 < b) :
    RiemannHypothesis ↔ ∃ C : ℝ, 0 ≤ C ∧
      ∀ J₀ : ℕ, ∃ J : ℕ, J₀ ≤ J ∧ ∀ j : ℕ, J ≤ j → (j : ℝ) ≤ b * (J : ℝ) →
      ε * dyadicGammaArithmetic (gammaParameterAt q j) j ≤
        C * Real.exp (criticalExponent (gammaParameterAt q j) * ((j : ℝ) * Real.log 2)) := by
  rw [rh_iff_cofinal_exact_dyadic_gamma_ramps q hEnum hε hb]
  constructor <;> rintro ⟨C, hC, hwin⟩
  all_goals
    refine ⟨C, hC, fun J₀ => ?_⟩
    obtain ⟨J, hJ, h⟩ := hwin (max J₀ 1)
    refine ⟨J, (le_max_left _ _).trans hJ, ?_⟩
    intro j hj hUpper
    have hjpos : 0 < j := Nat.zero_lt_one.trans_le ((le_max_right _ _).trans (hJ.trans hj))
    have ha : 0 < gammaParameterAt q j := (q (DyadicSquareBlockDraft.parameterIndex j)).2.1
    simpa only [dyadicGammaArithmetic_eq ha hjpos] using h j hj hUpper

end ScaleGammaSpectralDraft
