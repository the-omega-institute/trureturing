/- GID: D5/S3/Quantum/Information/GramGeometry/RealFiveByFiveLowerCompression
   generality: I
   mirror-B: D5/B/S3/Quantum/Information/GramGeometry/RealFiveByFiveLowerCompression
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Coupled trace caps force a negative determinant gap for a two-slice compression. -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Matrix
open scoped Matrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLowerCompression

-- Shared cost D, available budget M, positive tradeoff B, tail coefficient X.
private theorem coupled_trace_sq_le (C TJ D M B X : ℝ)
    (hD : 0 ≤ D) (hB : 0 < B) (hX : 0 ≤ X)
    (hC : C ^ 2 + B * D ≤ M) (hJ : TJ ^ 2 ≤ D * X) :
    B * (C - TJ) ^ 2 ≤ M * (B + X) := by
  by_cases hX0 : X = 0
  · subst X
    have hJ0 : TJ ^ 2 = 0 := le_antisymm (by simpa using hJ) (sq_nonneg TJ)
    have hTJ : TJ = 0 := (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hJ0
    have hCM : C ^ 2 ≤ M := by nlinarith only [hC, mul_nonneg hB.le hD]
    simpa [hTJ, mul_comm] using mul_le_mul_of_nonneg_left hCM hB.le
  · have hXp : 0 < X := lt_of_le_of_ne hX (Ne.symm hX0)
    have hweighted : X * C ^ 2 + B * TJ ^ 2 ≤ X * M := by
      have h1 := mul_le_mul_of_nonneg_left hC hX
      have h2 := mul_le_mul_of_nonneg_left hJ hB.le
      nlinarith only [h1, h2]
    have hp := mul_le_mul_of_nonneg_left hweighted (show 0 ≤ B + X by linarith)
    have hresult : X * (B * (C - TJ) ^ 2) ≤ X * (M * (B + X)) := by
      nlinarith only [hp, sq_nonneg (X * C + B * TJ)]
    exact le_of_mul_le_mul_left hresult hXp

-- Exact determinant separation, before imposing any lower spectral floor.
private theorem compression_det_gap_of_coupled_caps (C TJ D M B X comp U gap : ℝ)
    (hD : 0 ≤ D) (hB : 0 < B) (hX : 0 ≤ X)
    (hcomp : 0 ≤ comp) (hcap : comp + B * D ≤ M)
    (hJ : TJ ^ 2 ≤ D * X)
    (hU : 0 ≤ U) (hbound : M * (B + X) ≤ B * U ^ 2)
    (hgap : 0 < gap) (hret : U + gap < |C - TJ|) :
    comp - C ^ 2 < -gap ^ 2 := by
  have hs : (Real.sqrt comp) ^ 2 = comp := Real.sq_sqrt hcomp
  have hcoupled := coupled_trace_sq_le (Real.sqrt comp) (-|TJ|) D M B X
    hD hB hX (by rw [hs]; exact hcap) (by simpa only [neg_sq, sq_abs] using hJ)
  have hsumSq : (Real.sqrt comp + |TJ|) ^ 2 ≤ U ^ 2 := by
    apply le_of_mul_le_mul_left _ hB
    simpa only [sub_neg_eq_add] using hcoupled.trans hbound
  have hsum : Real.sqrt comp + |TJ| ≤ U :=
    (sq_le_sq₀ (add_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) hU).mp hsumSq
  have htri : |C - TJ| ≤ |C| + |TJ| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le C (-TJ)
  have hc : Real.sqrt comp + gap < |C| := by linarith
  have hcSq := (sq_lt_sq₀
    (add_nonneg (Real.sqrt_nonneg _) hgap.le) (abs_nonneg C)).mpr hc
  rw [sq_abs] at hcSq
  nlinarith only [hcSq, hs, mul_nonneg (Real.sqrt_nonneg comp) hgap.le]

/-- Shared-cost trace caps force a strictly negative determinant for a
symmetric two-by-two lower compression. -/
theorem det_lt_neg_sq_of_coupled_caps (a b TJ D M B X U gap C : ℝ)
    (hD : 0 ≤ D) (hB : 0 < B) (hX : 0 ≤ X)
    (hcomp : 0 ≤ a * b) (hcap : a * b + B * D ≤ M)
    (hJ : TJ ^ 2 ≤ D * X)
    (hU : 0 ≤ U) (hbound : M * (B + X) ≤ B * U ^ 2)
    (hgap : 0 < gap) (hret : U + gap < |C - TJ|) :
    let d := (!![a, C; C, b] : Matrix (Fin 2) (Fin 2) ℝ).det
    d < -gap ^ 2 := by
  dsimp only
  rw [Matrix.det_fin_two_of, ← pow_two]
  exact compression_det_gap_of_coupled_caps C TJ D M B X (a * b) U gap
    hD hB hX hcomp hcap hJ hU hbound hgap hret

end D5.S3.Quantum.Information.GramGeometry.RealFiveByFiveLowerCompression
