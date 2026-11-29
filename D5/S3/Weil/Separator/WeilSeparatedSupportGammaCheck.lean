import D5.S3.Weil.Separator.WeilSeparatedSupportGamma

open Set
open D5.S3.Weil.TestFunctions
open D5.S3.Weil.ZetaGamma.ArchimedeanJumpDecomposition
open D5.S3.Weil.Separator.WeilSeparatedSupportGamma

example (f : WeilTestFunction) (C : Finset ℝ)
    (hsep : (C : Set ℝ).Pairwise (fun c d => (2/3 : ℝ) ≤ |c-d|))
    (hsupp : ∀ x ∉ (⋃ c ∈ C, Icc (c-(1/130 : ℝ)) (c+1/130)), f x = 0) :
    (129439/84500 : ℝ) * l2Mass f ≤
      archimedeanConstant * l2Mass f + archimedeanJumpEnergy f := by
  have h := separated_support_gamma_lower f C (2/3) (1/130)
    (by norm_num) (by norm_num) (by norm_num) hsep hsupp
  norm_num at h
  exact h
