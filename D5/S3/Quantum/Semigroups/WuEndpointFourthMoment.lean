import D5.S3.Quantum.Semigroups.WuEndpointPrefixMajorization
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The fourth-moment comparison for the signed endpoint at `s = 1`. -/

noncomputable section

open Matrix BigOperators
open scoped ComplexOrder

namespace WuRankOneEndpointFloor

private abbrev endpointSpectrumIndex : Fin 4 ≃ Mode :=
  Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card Mode))

/-- The ordered spectrum gives nonnegative data for the classical inequality. -/
theorem endpoint_eigenvalues₀_nonneg {X : TwoMode} (hX : X.PosSemidef) (i : Fin 4) :
    0 ≤ hX.1.eigenvalues₀ i := by
  have h := hX.eigenvalues_nonneg (endpointSpectrumIndex i)
  change 0 ≤ hX.1.eigenvalues₀ (endpointSpectrumIndex.symm (endpointSpectrumIndex i)) at h
  simpa only [Equiv.symm_apply_apply] using h

/-- Real traces of powers, including the input cube and output fourth power, are sums
over the same ordered spectrum used in the majorization theorem. -/
theorem endpoint_trace_pow_re {X : TwoMode} (hX : X.IsHermitian) (n : ℕ) :
    (X ^ n).trace.re = ∑ i : Fin 4, hX.eigenvalues₀ i ^ n := by
  have hpow : X ^ n = Unitary.conjStarAlgAut ℂ TwoMode hX.eigenvectorUnitary
      (Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues) ^ n) := by
    rw [map_pow]
    exact congrArg (fun M : TwoMode => M ^ n) hX.spectral_theorem
  rw [hpow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, Matrix.diagonal_pow, Matrix.trace_diagonal,
    Complex.re_sum]
  simp only [Pi.pow_apply, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, Complex.ofReal_re]
  change (∑ j : Mode, hX.eigenvalues₀ (endpointSpectrumIndex.symm j) ^ n) = _
  exact endpointSpectrumIndex.symm.sum_comp (fun i : Fin 4 => hX.eigenvalues₀ i ^ n)

private theorem fourth_tangent (y z : ℝ) :
    4 * (y ^ 3 * (z - y)) ≤ z ^ 4 - y ^ 4 := by
  apply sub_nonneg.mp
  calc
    0 ≤ (z - y) ^ 2 * ((z + y) ^ 2 + 2 * y ^ 2) :=
      mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _)))
    _ = (z ^ 4 - y ^ 4) - 4 * (y ^ 3 * (z - y)) := by ring

private theorem fourth_sum_le_of_prefix {y z : Fin 4 → ℝ}
    (hy : Antitone y) (hy_nonneg : ∀ i, 0 ≤ y i)
    (hprefix : ∀ k : Fin 3, endpointPrefixSum y k ≤ endpointPrefixSum z k)
    (htotal : (∑ i : Fin 4, y i) = ∑ i : Fin 4, z i) :
    (∑ i : Fin 4, y i ^ 4) ≤ ∑ i : Fin 4, z i ^ 4 := by
  let d : Fin 4 → ℝ := fun i => z i - y i
  let w : Fin 4 → ℝ := fun i => y i ^ 3
  have hd0 : 0 ≤ d 0 := sub_nonneg.mpr (hprefix 0)
  have hd1 : 0 ≤ d 0 + d 1 := by
    have h := hprefix 1
    change y 0 + y 1 ≤ z 0 + z 1 at h
    dsimp only [d]
    linarith only [h]
  have hd2 : 0 ≤ d 0 + d 1 + d 2 := by
    have h := hprefix 2
    change y 0 + y 1 + y 2 ≤ z 0 + z 1 + z 2 at h
    dsimp only [d]
    linarith only [h]
  have hd3 : d 0 + d 1 + d 2 + d 3 = 0 := by
    simp only [Fin.sum_univ_four] at htotal
    dsimp only [d]
    linarith only [htotal]
  have hw : Antitone w := fun i j hij => pow_le_pow_left₀ (hy_nonneg j) (hy hij) 3
  have hw01 : 0 ≤ w 0 - w 1 := sub_nonneg.mpr (hw (by decide : (0 : Fin 4) ≤ 1))
  have hw12 : 0 ≤ w 1 - w 2 := sub_nonneg.mpr (hw (by decide : (1 : Fin 4) ≤ 2))
  have hw23 : 0 ≤ w 2 - w 3 := sub_nonneg.mpr (hw (by decide : (2 : Fin 4) ≤ 3))
  -- Summation by parts leaves three proper prefixes and a zero total difference.
  have hparts : (∑ i : Fin 4, w i * d i) =
      (w 0 - w 1) * d 0 + (w 1 - w 2) * (d 0 + d 1) +
        (w 2 - w 3) * (d 0 + d 1 + d 2) + w 3 * (d 0 + d 1 + d 2 + d 3) := by
    rw [Fin.sum_univ_four]
    ring
  have hweighted : 0 ≤ ∑ i : Fin 4, w i * d i := by
    rw [hparts, hd3, mul_zero, add_zero]
    exact add_nonneg (add_nonneg (mul_nonneg hw01 hd0) (mul_nonneg hw12 hd1))
      (mul_nonneg hw23 hd2)
  have htangent : (∑ i : Fin 4, 4 * (w i * d i)) ≤ ∑ i : Fin 4, (z i ^ 4 - y i ^ 4) :=
    Finset.sum_le_sum (fun i _ => fourth_tangent (y i) (z i))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at htangent
  exact sub_nonneg.mp ((mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hweighted).trans htangent)

/-- The fourth trace moment of the actual signed channel is bounded by that of
the classical two-bit convolution of the input spectrum. -/
theorem A₁_fourth_moment_le (X : TwoMode) (hX : X.PosSemidef) :
    ((A₁ X) ^ 4).trace.re ≤ ∑ i : Fin 4, (endpointClassical hX.1.eigenvalues₀ i) ^ 4 := by
  let hY := A₁_isHermitian X hX.1
  have hY_nonneg (i : Fin 4) : 0 ≤ hY.eigenvalues₀ i :=
    endpoint_eigenvalues₀_nonneg (A₁_posSemidef X hX) i
  obtain ⟨_, hprefix, htotal⟩ := A₁_spectral_majorization X hX.1
  rw [endpoint_trace_pow_re hY 4]
  exact fourth_sum_le_of_prefix hY.eigenvalues₀_antitone hY_nonneg hprefix htotal

end WuRankOneEndpointFloor
