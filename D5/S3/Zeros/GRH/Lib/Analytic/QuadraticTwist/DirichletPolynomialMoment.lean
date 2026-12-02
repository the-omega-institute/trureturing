/- GID: D5/S3/Zeros/GRH/Lib/Analytic/QuadraticTwist/DirichletPolynomialMoment
   generality: G
   mirror-B: D5/B/S3/Zeros/GRH/Lib/Analytic/QuadraticTwist/DirichletPolynomialMoment
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite weighted second moment for Jacobi-symbol Dirichlet polynomials. -/

import D5.S3.Zeros.GRH.Lib.Analytic.QuadraticTwist.ZeroFreeTwist

/-! # Finite Jacobi polynomial moments -/

set_option autoImplicit false

open Finset NumberTheorySymbols
open scoped ComplexConjugate

private theorem jacobiPolynomialSecondMoment_expand (S : Finset ℕ)
    (hS : ∀ n ∈ S, 0 < n) (u : ℕ → ℂ) (X : ℕ) :
    (↑(∑ d ∈ Ioc X (2 * X), ‖∑ n ∈ S, u n * (J(-(d : ℤ) | n) : ℂ)‖ ^ 2) : ℂ) =
      ∑ p ∈ S ×ˢ S, (u p.1 * conj (u p.2)) *
        ∑ d ∈ Ioc X (2 * X), (J(-(d : ℤ) | p.1 * p.2) : ℂ) := by
  calc
    _ = ∑ d ∈ Ioc X (2 * X), ∑ n ∈ S, ∑ m ∈ S,
          (u n * conj (u m)) * (J(-(d : ℤ) | n * m) : ℂ) := by
      rw [Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro d _
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m hm
      simp only [map_mul, map_intCast, jacobiSym.mul_right' _ (hS n hn).ne' (hS m hm).ne',
        Int.cast_mul]
      ring
    _ = _ := by
      rw [Finset.sum_product, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro m _
      rw [Finset.mul_sum]

/-- On `X < d ≤ 2X`, the second moment of a finite Jacobi polynomial with complex coefficients
is bounded by `X` times the coefficient weights for the square resonances `nm` and `2nm`,
plus four times the Pólya–Vinogradov weights on the other ordered pairs. -/
theorem sum_sq_jacobiPolynomial_le (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n)
    (u : ℕ → ℂ) (X : ℕ) :
    ∑ d ∈ Ioc X (2 * X), ‖∑ n ∈ S, u n * (J(-(d : ℤ) | n) : ℂ)‖ ^ 2 ≤
      (X : ℝ) * ∑ p ∈ (S ×ˢ S).filter (fun p ↦ IsSquare (p.1 * p.2) ∨ IsSquare (2 * (p.1 * p.2))),
        ‖u p.1 * u p.2‖ +
      4 * ∑ p ∈ (S ×ˢ S).filter (fun p ↦ ¬ (IsSquare (p.1 * p.2) ∨ IsSquare (2 * (p.1 * p.2)))),
        Real.sqrt (↑(p.1 * p.2) : ℝ) * (1 + Real.log (↑(p.1 * p.2) : ℝ)) * ‖u p.1 * u p.2‖ := by
  classical
  have hcard : (Ioc X (2 * X)).card = X := by
    rw [Nat.card_Ioc]
    omega
  have norm_interval_le (k : ℕ) : ‖∑ d ∈ Ioc X (2 * X), (J(-(d : ℤ) | k) : ℂ)‖ ≤ X := by
    calc
      _ ≤ ∑ _ ∈ Ioc X (2 * X), (1 : ℝ) := by
        apply norm_sum_le_of_le
        intro d _
        rcases jacobiSym.trichotomy (-(d : ℤ)) k with h | h | h <;> simp [h]
      _ = X := by simp [hcard]
  have norm_interval_le_pv (k : ℕ) (hk : k ≠ 0) (h : ¬IsSquare k) (h₂ : ¬IsSquare (2 * k)) :
      ‖∑ d ∈ Ioc X (2 * X), (J(-(d : ℤ) | k) : ℂ)‖ ≤
        4 * Real.sqrt k * (1 + Real.log k) := by
    have hdisjoint : Disjoint (Ioc 0 X) (Ioc X (2 * X)) := by
      rw [Finset.disjoint_left]
      intro d hd hd'
      exact (Finset.mem_Ioc.mp hd').1.not_ge (Finset.mem_Ioc.mp hd).2
    have hunion := Ioc_union_Ioc_eq_Ioc (Nat.zero_le X) (show X ≤ 2 * X by omega)
    have hprefix : (∑ d ∈ Ioc X (2 * X), (J(-(d : ℤ) | k) : ℂ)) =
        (∑ d ∈ Ioc 0 (2 * X), (J(-(d : ℤ) | k) : ℂ)) -
          (∑ d ∈ Ioc 0 X, (J(-(d : ℤ) | k) : ℂ)) := by
      rw [← hunion, Finset.sum_union hdisjoint, add_sub_cancel_left]
    calc
      _ ≤ 2 * Real.sqrt k * (1 + Real.log k) + 2 * Real.sqrt k * (1 + Real.log k) := by
        rw [hprefix]
        exact (norm_sub_le _ _).trans
          (add_le_add (norm_sum_jacobiSym_le hk h h₂ (2 * X)) (norm_sum_jacobiSym_le hk h h₂ X))
      _ = _ := by ring
  have hmoment := congrArg Complex.re (jacobiPolynomialSecondMoment_expand S hS u X)
  simp only [Complex.ofReal_re] at hmoment
  rw [hmoment]
  refine (Complex.re_le_norm _).trans ?_
  conv_rhs => simp only [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply norm_sum_le_of_le
  intro p hp
  obtain ⟨hn, hm⟩ := Finset.mem_product.mp hp
  have hk : p.1 * p.2 ≠ 0 := (Nat.mul_pos (hS _ hn) (hS _ hm)).ne'
  simp only [norm_mul, Complex.norm_conj]
  by_cases h : IsSquare (p.1 * p.2) ∨ IsSquare (2 * (p.1 * p.2))
  · simp only [h, ite_true, not_true_eq_false, ite_false, mul_zero, add_zero]
    calc
      _ ≤ (‖u p.1‖ * ‖u p.2‖) * (X : ℝ) :=
        mul_le_mul_of_nonneg_left (norm_interval_le _) (by positivity)
      _ = _ := by ring
  · simp only [h, ite_false, not_false_eq_true, ite_true, mul_zero, zero_add]
    calc
      _ ≤ (‖u p.1‖ * ‖u p.2‖) * (4 * Real.sqrt (↑(p.1 * p.2) : ℝ) *
          (1 + Real.log (↑(p.1 * p.2) : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (norm_interval_le_pv _ hk (fun h₁ ↦ h (.inl h₁)) (fun h₂ ↦ h (.inr h₂))) (by positivity)
      _ = _ := by ring
