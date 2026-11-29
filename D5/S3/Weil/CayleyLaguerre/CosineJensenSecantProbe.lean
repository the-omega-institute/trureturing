import D5.S3.Weil.CayleyLaguerre.CosineJensenSecant

open Polynomial
open D5.S3.Zeros.Jensen.JensenPolynomialObstruction
open D5.S3.Weil.CayleyLaguerre.CosineJensenHeatObstruction
open D5.S3.Weil.CayleyLaguerre.CosineJensenSecant

example (c t : ℝ) :
    PolynomialHyperbolic (jensenPolynomial (cosineHeatJet c t) 2 0) ↔
      -Real.exp t ≤ c := by
  rw [cosine_jensen_secant_iff c t 1 (by omega)]
  simp only [Nat.cast_one, div_one, Real.cos_pi, pow_one, mul_neg_one]
  constructor
  · exact And.left
  · intro hc; exact ⟨hc, by linarith⟩

example (c t : ℝ) :
    PolynomialHyperbolic (jensenPolynomial (cosineHeatJet c t) 3 0) ↔
      -Real.exp t ≤ c := by
  have h := cosine_jensen_secant_iff c t 2 (by omega)
  simpa [Real.cos_pi_div_two, (Real.exp_pos t).le] using h

example (t : ℝ) :
    ¬ PolynomialHyperbolic (jensenPolynomial (cosineHeatJet (9 * Real.exp t) t) 4 0) := by
  intro hp
  have h := (cosine_jensen_secant_iff (9 * Real.exp t) t 3 (by omega)).mp hp
  norm_num [Real.cos_pi_div_three] at h
  nlinarith [Real.exp_pos t]

example (t : ℝ) :
    ¬ PolynomialHyperbolic (jensenPolynomial (cosineHeatJet (-Real.exp t) t) 1 0) := by
  have hzero : cosineHeatJet (-Real.exp t) t 0 = 0 := by simp [cosineHeatJet]
  have hone : cosineHeatJet (-Real.exp t) t 1 = 0 := by
    rw [positive_jet _ _ _ (by omega)]
    simp
  have hpoly : jensenPolynomial (cosineHeatJet (-Real.exp t) t) 1 0 = 0 := by
    simp [jensenPolynomial, Finset.sum_range_succ, hzero, hone]
  intro hp
  have hn := hp Complex.I (by simp [hpoly])
  norm_num at hn
