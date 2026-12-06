/- GID: D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne
   generality: G
   mirror-B: D5/B/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne.dencil_conjecture_24_1; instance=D5/S3/Analytic/Polynomial/DencilConjectureTwentyFourOne/Degree25.degree_25_checked
   digest: Resolve Dencil Conjecture 24.1 for all odd degrees and the full source intervals. -/
import D5.S3.Analytic.Polynomial.DencilEndpointFinite23
import D5.S3.Analytic.Polynomial.DencilThreshold77
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree25
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree27
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree29
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree31
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree33
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree35
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree37
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree39
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree41
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree43
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree45
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree47
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree49
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree51
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree53
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree55
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree57
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree59
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree61
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree63
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree65
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree67
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree69
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree71
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree73
import D5.S3.Analytic.Polynomial.DencilConjectureTwentyFourOne.Degree75

open Polynomial

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

private theorem residual_checked {n : ℕ} (hodd : Odd n) (hlo : 23 < n) (hhi : n < 77) :
    checkEndpointMinimum n 8 = true := by
  obtain ⟨k, hk⟩ := hodd
  have degrees : n = 25 ∨ n = 27 ∨ n = 29 ∨ n = 31 ∨
    n = 33 ∨ n = 35 ∨ n = 37 ∨ n = 39 ∨
    n = 41 ∨ n = 43 ∨ n = 45 ∨ n = 47 ∨
    n = 49 ∨ n = 51 ∨ n = 53 ∨ n = 55 ∨
    n = 57 ∨ n = 59 ∨ n = 61 ∨ n = 63 ∨
    n = 65 ∨ n = 67 ∨ n = 69 ∨ n = 71 ∨
    n = 73 ∨ n = 75 := by omega
  rcases degrees with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact degree_25_checked
  · exact degree_27_checked
  · exact degree_29_checked
  · exact degree_31_checked
  · exact degree_33_checked
  · exact degree_35_checked
  · exact degree_37_checked
  · exact degree_39_checked
  · exact degree_41_checked
  · exact degree_43_checked
  · exact degree_45_checked
  · exact degree_47_checked
  · exact degree_49_checked
  · exact degree_51_checked
  · exact degree_53_checked
  · exact degree_55_checked
  · exact degree_57_checked
  · exact degree_59_checked
  · exact degree_61_checked
  · exact degree_63_checked
  · exact degree_65_checked
  · exact degree_67_checked
  · exact degree_69_checked
  · exact degree_71_checked
  · exact degree_73_checked
  · exact degree_75_checked

/-- Dencil, arXiv:2612.04540v1, Conjecture 24.1, on its full domain. -/
theorem dencil_conjecture_24_1 :
    ∀ (n : ℕ) (α x : ℝ), Odd n → 3 ≤ n → 1 < α → α ≤ 2 →
      -1 ≤ x → x ≤ 1 → (Q α n).eval (-1) ≤ (Q α n).eval x := by
  change conjecture
  intro n α x hodd hn hα hα₂ hx₀ hx₁
  by_cases hlow : n ≤ 23
  · exact odd_endpoint_minimum_le_23 hodd hn hlow hα hα₂ hx₀ hx₁
  by_cases hhigh : 77 ≤ n
  · exact sub_nonneg.mp
      (endpoint_minimum_of_odd_degree_ge_77 hodd hhigh hα hα₂ hx₀ hx₁).1
  exact endpoint_minimum_of_check hn
    (residual_checked hodd (lt_of_not_ge hlow) (lt_of_not_ge hhigh)) hα hα₂ hx₀ hx₁

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
