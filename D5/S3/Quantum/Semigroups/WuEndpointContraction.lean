import D5.S3.Quantum.Semigroups.WuEndpointFourthMoment
import D5.S3.Quantum.Semigroups.WuEndpointTwoBitTensorization
import D5.S3.Quantum.Semigroups.WuRankOneEndpointDeficit
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Wu 3.14 and its equality case at `s = 1` for the signed two-mode channel.

The endpoint equality argument follows §§1–2 of `wu-near-endpoint-all-rank-proof.txt`,
the audited ordinary proof of near-endpoint existence. -/

noncomputable section

open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace WuRankOneEndpointFloor

/-- The trace-moment inequality on the entire positive semidefinite cone. -/
theorem A₁_endpoint_trace_moment_le (X : TwoMode) (hX : X.PosSemidef) :
    4 * (((A₁ X) ^ (4 : ℕ)).trace.re) ^ (3 : ℕ) ≤
      ((X ^ (3 : ℕ)).trace.re) ^ (4 : ℕ) := by
  have hclassical := endpointClassical_moment_le hX.1.eigenvalues₀
    (endpoint_eigenvalues₀_nonneg hX)
  rw [← endpoint_trace_pow_re hX.1 3] at hclassical
  have hfourth_nonneg : 0 ≤ ((A₁ X) ^ (4 : ℕ)).trace.re :=
    (Complex.nonneg_iff.mp ((A₁_posSemidef X hX).pow 4).trace_nonneg).1
  have hmean :
      (((A₁ X) ^ (4 : ℕ)).trace.re / 4) ^ (3 : ℕ) ≤
        ((X ^ (3 : ℕ)).trace.re / 4) ^ (4 : ℕ) :=
    (pow_le_pow_left₀ (div_nonneg hfourth_nonneg (by norm_num))
      (div_le_div_of_nonneg_right (A₁_fourth_moment_le X hX) (by norm_num)) 3).trans
      hclassical
  calc
    _ = 4 ^ (4 : ℕ) * (((A₁ X) ^ (4 : ℕ)).trace.re / 4) ^ (3 : ℕ) := by ring
    _ ≤ 4 ^ (4 : ℕ) * ((X ^ (3 : ℕ)).trace.re / 4) ^ (4 : ℕ) :=
      mul_le_mul_of_nonneg_left hmean (by norm_num)
    _ = _ := by ring

theorem A₁_endpoint_trace_moment_one :
    4 * (((A₁ (1 : TwoMode)) ^ (4 : ℕ)).trace.re) ^ (3 : ℕ) =
      (((1 : TwoMode) ^ (3 : ℕ)).trace.re) ^ (4 : ℕ) := by
  norm_num [A₁_one, Matrix.trace_one, Complex.natCast_re, Mode, Bit, Fintype.card_prod]

private theorem endpoint_eq_smul_one_of_eigenvalues₀_eq {X : TwoMode} (hX : X.IsHermitian)
    {c : ℝ} (hconst : ∀ i : Fin 4, hX.eigenvalues₀ i = c) :
    X = (c : ℂ) • (1 : TwoMode) := by
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues : Mode → ℂ) =
      (c : ℂ) • (1 : TwoMode) := by
    have hentries : (RCLike.ofReal ∘ hX.eigenvalues : Mode → ℂ) =
        (c : ℂ) • (1 : Mode → ℂ) := by
      funext i
      have hi : hX.eigenvalues i = c := by
        unfold Matrix.IsHermitian.eigenvalues
        exact hconst _
      simp only [Function.comp_apply, hi, RCLike.ofReal_eq_complex_ofReal,
        Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    rw [hentries, Matrix.diagonal_smul, Matrix.diagonal_one']
  calc
    X = Unitary.conjStarAlgAut ℂ TwoMode hX.eigenvectorUnitary
        (Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues)) := hX.spectral_theorem
    _ = _ := by rw [hdiag, map_smul, map_one]

/-- The signed endpoint has a strict trace-moment bound off the nonnegative scalar ray. -/
theorem A₁_endpoint_trace_moment_lt (X : TwoMode) (hX : X.PosSemidef)
    (hscalar : ¬ ∃ c : ℝ, 0 ≤ c ∧ X = (c : ℂ) • (1 : TwoMode)) :
    4 * (((A₁ X) ^ (4 : ℕ)).trace.re) ^ (3 : ℕ) <
      ((X ^ (3 : ℕ)).trace.re) ^ (4 : ℕ) := by
  have hnonconst : ¬ ∀ i : Fin 4, hX.1.eigenvalues₀ i = hX.1.eigenvalues₀ 0 := by
    intro hconst
    exact hscalar ⟨hX.1.eigenvalues₀ 0, endpoint_eigenvalues₀_nonneg hX 0,
      endpoint_eq_smul_one_of_eigenvalues₀_eq hX.1 hconst⟩
  have hclassical := endpointClassical_moment_lt hX.1.eigenvalues₀
    (endpoint_eigenvalues₀_nonneg hX) hnonconst
  rw [← endpoint_trace_pow_re hX.1 3] at hclassical
  have hfourth_nonneg : 0 ≤ ((A₁ X) ^ (4 : ℕ)).trace.re :=
    (Complex.nonneg_iff.mp ((A₁_posSemidef X hX).pow 4).trace_nonneg).1
  have hmean :
      (((A₁ X) ^ (4 : ℕ)).trace.re / 4) ^ (3 : ℕ) <
        ((X ^ (3 : ℕ)).trace.re / 4) ^ (4 : ℕ) :=
    (pow_le_pow_left₀ (div_nonneg hfourth_nonneg (by norm_num))
      (div_le_div_of_nonneg_right (A₁_fourth_moment_le X hX) (by norm_num)) 3).trans_lt
      hclassical
  calc
    _ = 4 ^ (4 : ℕ) * (((A₁ X) ^ (4 : ℕ)).trace.re / 4) ^ (3 : ℕ) := by ring
    _ < 4 ^ (4 : ℕ) * ((X ^ (3 : ℕ)).trace.re / 4) ^ (4 : ℕ) :=
      mul_lt_mul_of_pos_left hmean (by norm_num)
    _ = _ := by ring

/-- Exact trace-moment equality holds precisely on the nonnegative scalar ray. -/
theorem A₁_endpoint_trace_moment_eq_iff (X : TwoMode) (hX : X.PosSemidef) :
    4 * (((A₁ X) ^ (4 : ℕ)).trace.re) ^ (3 : ℕ) =
      ((X ^ (3 : ℕ)).trace.re) ^ (4 : ℕ) ↔
    ∃ c : ℝ, 0 ≤ c ∧ X = (c : ℂ) • (1 : TwoMode) := by
  constructor
  · intro heq
    by_contra hscalar
    exact (A₁_endpoint_trace_moment_lt X hX hscalar).ne heq
  · rintro ⟨c, _hc, rfl⟩
    simp only [map_smul, A₁_one, smul_pow, one_pow, Matrix.trace_smul, smul_eq_mul,
      ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    norm_num [Matrix.trace_one, Complex.natCast_re, Mode, Bit, Fintype.card_prod] <;> ring

theorem scale₁_pow_twelve : scale₁ ^ (12 : ℕ) = 4 := by
  unfold scale₁
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
    show (1 / 6 : ℝ) * ((12 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast] <;> norm_num

private theorem schatten_pow_mul_of_psd {X : TwoMode} (hX : X.PosSemidef)
    (p k : ℕ) (hp : 0 < (p : ℝ)) :
    schattenNorm X (p : ℝ) ^ (p * k) = ((X ^ p).trace.re) ^ k := by
  have hmoment : CFC.rpow X (p : ℝ) = X ^ p := CFC.rpow_natCast X p hX.nonneg
  rw [pow_mul, ← Real.rpow_natCast (schattenNorm X (p : ℝ)) p,
    KernelSchattenDeficit.schatten_rpow_of_psd hX hp, hmoment]

private theorem schatten_three_pow_twelve (X : TwoMode) (hX : X.PosSemidef) :
    schattenNorm X 3 ^ (12 : ℕ) = ((X ^ (3 : ℕ)).trace.re) ^ (4 : ℕ) :=
  schatten_pow_mul_of_psd hX 3 4 (by norm_num)

private theorem T₁_schatten_pow_twelve (X : TwoMode) (hX : X.PosSemidef) :
    schattenNorm (T₁ X) 4 ^ (12 : ℕ) =
      4 * (((A₁ X) ^ (4 : ℕ)).trace.re) ^ (3 : ℕ) := by
  have hscale : (scale₁ ^ (4 : ℕ)) ^ (3 : ℕ) = 4 :=
    (pow_mul scale₁ 4 3).symm.trans scale₁_pow_twelve
  calc
    _ = (((T₁ X) ^ (4 : ℕ)).trace.re) ^ (3 : ℕ) :=
      schatten_pow_mul_of_psd (T₁_positive hX) 4 3 (by norm_num)
    _ = _ := by
      rw [T₁_apply, smul_pow, Matrix.trace_smul, Complex.smul_re, smul_eq_mul, mul_pow, hscale]

/-- The unnormalized Schatten `3 → 4` bound for the scaled signed endpoint. -/
theorem T₁_schatten_three_to_four (X : TwoMode) (hX : X.PosSemidef) :
    schattenNorm (T₁ X) 4 ≤ schattenNorm X 3 := by
  apply (pow_le_pow_iff_left₀ (schattenNorm_nonneg (T₁ X) 4) (schattenNorm_nonneg X 3)
    (by decide : (12 : ℕ) ≠ 0)).mp
  rw [T₁_schatten_pow_twelve X hX, schatten_three_pow_twelve X hX]
  exact A₁_endpoint_trace_moment_le X hX

theorem T₁_schatten_three_to_four_one :
    schattenNorm (T₁ (1 : TwoMode)) 4 = schattenNorm (1 : TwoMode) 3 := by
  apply (pow_left_inj₀ (schattenNorm_nonneg (T₁ 1) 4) (schattenNorm_nonneg (1 : TwoMode) 3)
    (by decide : (12 : ℕ) ≠ 0)).mp
  have hI : (1 : TwoMode).PosSemidef := Matrix.PosSemidef.one
  rw [T₁_schatten_pow_twelve 1 hI, schatten_three_pow_twelve 1 hI]
  exact A₁_endpoint_trace_moment_one

/-- The kernel deficit at `s = 1` with the endpoint bound discharged. -/
theorem T₁_endpoint_kernel_deficit (X : TwoMode) (hX : X.PosSemidef)
    (v : Mode → ℂ) (hv : star v ⬝ᵥ v = 1) (hker : X *ᵥ v = 0) :
    schattenNorm (T₁ X) 4 ^ (3 / 2 : ℝ) ≤
      (1 - (scale₁ * floor₁) ^ (3 / 2 : ℝ)) * schattenNorm X 3 ^ (3 / 2 : ℝ) :=
  T₁_endpoint_deficit T₁_schatten_three_to_four X hX v hv hker

end WuRankOneEndpointFloor
