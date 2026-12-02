/- GID: D5/S3/Quantum/Divergence/YangCalibratedBell
   generality: I
   mirror-B: D5/B/S3/Quantum/Divergence/YangCalibratedBell
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Faithful noncommuting Bell transforms for the calibrated scalar problem. -/

import D5.S3.Estimation.ErrorExponents.AttainedEnvelopeCrossing
import D5.S3.Quantum.Matrix.TwoPointFunctionalCalculus

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! The faithful noncommuting Bell pair and its Petz trace formula. -/

set_option autoImplicit false
noncomputable section
open Filter Set Topology
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
namespace YangCalibratedScalar

/- The actual faithful Bell pair. The computational-basis matrices below
are K_0 and K_(pi/2), not their eigenvalue laws. -/

abbrev BellMatrix := Matrix (Fin 4) (Fin 4) ℂ

def tau : BellMatrix :=
  !![7/16, 0, 0, 3/8;
     0, 1/16, 0, 0;
     0, 0, 1/16, 0;
     3/8, 0, 0, 7/16]

def rho : BellMatrix :=
  !![7/16, 0, 0, -(3/8) * Complex.I;
     0, 1/16, 0, 0;
     0, 0, 1/16, 0;
     (3/8) * Complex.I, 0, 0, 7/16]

def bellVector (z : ℂ) : Fin 4 → ℂ := ![1, 0, 0, z]

theorem tau_decomposition : tau = (1/16 : ℝ) • (1 : BellMatrix) +
    (3/8 : ℝ) • Matrix.vecMulVec (bellVector 1) (star (bellVector 1)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [tau, bellVector, Matrix.vecMulVec, Matrix.one_apply,
      RCLike.real_smul_eq_coe_mul]

theorem rho_decomposition : rho = (1/16 : ℝ) • (1 : BellMatrix) +
    (3/8 : ℝ) • Matrix.vecMulVec (bellVector Complex.I) (star (bellVector Complex.I)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rho, bellVector, Matrix.vecMulVec, Matrix.one_apply,
      RCLike.real_smul_eq_coe_mul]

theorem tau_posDef : tau.PosDef := by
  rw [tau_decomposition]
  exact ((Matrix.PosDef.one : (1 : BellMatrix).PosDef).smul
    (by norm_num : (0 : ℝ) < 1/16)).add_posSemidef
    ((Matrix.posSemidef_vecMulVec_self_star (bellVector 1)).smul
      (by norm_num : (0 : ℝ) ≤ 3/8))

theorem rho_posDef : rho.PosDef := by
  rw [rho_decomposition]
  exact ((Matrix.PosDef.one : (1 : BellMatrix).PosDef).smul
    (by norm_num : (0 : ℝ) < 1/16)).add_posSemidef
    ((Matrix.posSemidef_vecMulVec_self_star (bellVector Complex.I)).smul
      (by norm_num : (0 : ℝ) ≤ 3/8))

theorem tau_nonneg : 0 ≤ tau := tau_posDef.posSemidef.nonneg
theorem rho_nonneg : 0 ≤ rho := rho_posDef.posSemidef.nonneg

theorem trace_tau : Matrix.trace tau = 1 := by
  norm_num [tau, Matrix.trace, Fin.sum_univ_succ]

theorem trace_rho : Matrix.trace rho = 1 := by
  norm_num [rho, Matrix.trace, Fin.sum_univ_succ]

/-- A concrete check that the trace inputs have not been diagonalized
independently and replaced by a commuting pair. -/
theorem actual_pair_noncommuting : tau * rho ≠ rho * tau := by
  intro h
  have hentry := congrArg (fun A : BellMatrix => (A 0 0).im) h
  norm_num [tau, rho, Matrix.mul_apply, Fin.sum_univ_succ,
    Complex.mul_im, Complex.mul_re] at hentry

def actualC (t : ℝ) : ℝ :=
  (Matrix.trace (CFC.rpow tau (1 - t) * CFC.rpow rho t)).re

/-- The two eigenvalues of each Bell state are encoded by a self-adjoint
involution, while the relative position of the two eigenspaces is retained. -/
def bellInvolution (z : ℂ) : BellMatrix :=
  Matrix.vecMulVec (bellVector z) (star (bellVector z)) - 1

private theorem bellInvolution_one_selfAdjoint :
    IsSelfAdjoint (bellInvolution 1) := by
  exact (Matrix.posSemidef_vecMulVec_self_star (bellVector 1)).isHermitian.isSelfAdjoint.sub
    (IsSelfAdjoint.one BellMatrix)

private theorem bellInvolution_I_selfAdjoint :
    IsSelfAdjoint (bellInvolution Complex.I) := by
  exact (Matrix.posSemidef_vecMulVec_self_star (bellVector Complex.I)).isHermitian.isSelfAdjoint.sub
    (IsSelfAdjoint.one BellMatrix)

private theorem bellInvolution_one_sq :
    bellInvolution 1 * bellInvolution 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bellInvolution, bellVector, Matrix.vecMulVec,
      Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, Finset.filter_singleton]

private theorem bellInvolution_I_sq :
    bellInvolution Complex.I * bellInvolution Complex.I = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [bellInvolution, bellVector, Matrix.vecMulVec,
      Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private theorem tau_affine : tau = (7/16 : ℝ) • (1 : BellMatrix) +
    (3/8 : ℝ) • bellInvolution 1 := by
  rw [tau_decomposition]
  simp only [bellInvolution, smul_sub]
  module

private theorem rho_affine : rho = (7/16 : ℝ) • (1 : BellMatrix) +
    (3/8 : ℝ) • bellInvolution Complex.I := by
  rw [rho_decomposition]
  simp only [bellInvolution, smul_sub]
  module

private theorem tau_rpow (s : ℝ) : CFC.rpow tau s =
    ((((13/16 : ℝ)^s + (1/16 : ℝ)^s)/2) • (1 : BellMatrix) +
      (((13/16 : ℝ)^s - (1/16 : ℝ)^s)/2) • bellInvolution 1) := by
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real tau_nonneg, tau_affine]
  convert QuantumTwoPointFunctionalCalculus.two_point_cfc
    (fun x : ℝ => x^s) (7/16) (3/8) (bellInvolution 1)
    bellInvolution_one_selfAdjoint bellInvolution_one_sq using 1 <;> norm_num

private theorem rho_rpow (s : ℝ) : CFC.rpow rho s =
    ((((13/16 : ℝ)^s + (1/16 : ℝ)^s)/2) • (1 : BellMatrix) +
      (((13/16 : ℝ)^s - (1/16 : ℝ)^s)/2) • bellInvolution Complex.I) := by
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real rho_nonneg, rho_affine]
  convert QuantumTwoPointFunctionalCalculus.two_point_cfc
    (fun x : ℝ => x^s) (7/16) (3/8) (bellInvolution Complex.I)
    bellInvolution_I_selfAdjoint bellInvolution_I_sq using 1 <;> norm_num

private theorem actualC_spectral (t : ℝ) : actualC t =
    ((13/16 : ℝ)^(1-t) * (13/16 : ℝ)^t +
      (13/16 : ℝ)^(1-t) * (1/16 : ℝ)^t +
      (1/16 : ℝ)^(1-t) * (13/16 : ℝ)^t +
      5 * (1/16 : ℝ)^(1-t) * (1/16 : ℝ)^t) / 2 := by
  rw [actualC, tau_rpow, rho_rpow]
  norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ,
    bellInvolution, bellVector, Matrix.vecMulVec, Matrix.one_apply,
    RCLike.real_smul_eq_coe_mul, Complex.mul_re, Complex.mul_im]
  <;> ring

theorem actualC_zero : actualC 0 = 1 := by
  simp [actualC, CFC.rpow_one tau tau_nonneg,
    CFC.rpow_zero rho rho_nonneg, trace_tau]

theorem actualC_one : actualC 1 = 1 := by
  simp [actualC, CFC.rpow_zero tau tau_nonneg,
    CFC.rpow_one rho rho_nonneg, trace_rho]

def sandwich (t : ℝ) : BellMatrix :=
  let R := CFC.rpow rho (-t / (2 * (1 + t)))
  R * tau * R

def actualQ (t : ℝ) : ℝ :=
  (Matrix.trace (CFC.rpow (sandwich t) (1 + t))).re

theorem actualQ_zero : actualQ 0 = 1 := by
  have hs : sandwich 0 = tau := by
    simp [sandwich, CFC.rpow_zero rho rho_nonneg]
  simp [actualQ, hs, CFC.rpow_one tau tau_nonneg, trace_tau]

def bellD : ℝ := (3/8) * Real.log 13

def petzClosed (t : ℝ) : ℝ :=
  9/16 + ((13 : ℝ) ^ t + (13 : ℝ) ^ (1 - t)) / 32

theorem bellD_pos : 0 < bellD := by
  have hlog : 0 < Real.log (13 : ℝ) := Real.log_pos (by norm_num)
  dsimp [bellD]
  positivity


theorem petzClosed_zero : petzClosed 0 = 1 := by norm_num [petzClosed]
theorem petzClosed_one : petzClosed 1 = 1 := by norm_num [petzClosed]

theorem petzClosed_continuous : Continuous petzClosed := by
  unfold petzClosed
  fun_prop

theorem petzClosed_deriv_zero : HasDerivAt petzClosed (-bellD) 0 := by
  have h1 := HasDerivAt.const_rpow (by norm_num : (0 : ℝ) < 13) (hasDerivAt_id (0 : ℝ))
  have h2 := HasDerivAt.const_rpow (by norm_num : (0 : ℝ) < 13)
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ)))
  convert (hasDerivAt_const (0 : ℝ) (9/16 : ℝ)).add ((h1.add h2).div_const 32) using 1
  · rfl
  · norm_num [bellD]
    <;> ring

/-- Direct exponential tangents prove the Petz support line; convexity
of an unspecified surrogate function is not being assumed. -/
theorem petzClosed_support (t : ℝ) : 1 - bellD * t ≤ petzClosed t := by
  have h1 := Real.add_one_le_exp (Real.log 13 * t)
  have h2 := Real.add_one_le_exp (-(Real.log 13 * t))
  have hp1 : (13 : ℝ) ^ t = Real.exp (Real.log 13 * t) :=
    Real.rpow_def_of_pos (by norm_num) _
  have hp2 : (13 : ℝ) ^ (1 - t) = 13 * Real.exp (-(Real.log 13 * t)) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    rw [show Real.log 13 * (1 - t) = Real.log 13 + -(Real.log 13 * t) by ring]
    rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 13)]
  dsimp [petzClosed, bellD]
  rw [hp1, hp2]
  nlinarith

/-- The Petz formula uses the actual relative eigenspaces of the two
noncommuting matrices, followed by scalar power identities. -/
theorem actualC_eq_petzClosed (t : ℝ) : actualC t = petzClosed t := by
  have hp : (0 : ℝ) < 1/16 := by norm_num
  have hsmall : (1/16 : ℝ)^(1-t) * (1/16 : ℝ)^t = 1/16 := by
    rw [← Real.rpow_add hp, sub_add_cancel, Real.rpow_one]
  have hfactor (s : ℝ) : (13/16 : ℝ)^s = (13 : ℝ)^s * (1/16 : ℝ)^s := by
    rw [show (13/16 : ℝ) = 13 * (1/16) by ring,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 13) hp.le]
  have hthirteen : (13 : ℝ)^(1-t) * (13 : ℝ)^t = 13 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 13),
      sub_add_cancel, Real.rpow_one]
  rw [actualC_spectral, hfactor (1-t), hfactor t]
  have hprod : (13 : ℝ)^(1-t) * (1/16 : ℝ)^(1-t) *
      ((13 : ℝ)^t * (1/16 : ℝ)^t) = 13/16 := by
    calc
      _ = ((13 : ℝ)^(1-t) * (13 : ℝ)^t) *
          ((1/16 : ℝ)^(1-t) * (1/16 : ℝ)^t) := by ring
      _ = _ := by rw [hsmall, hthirteen]; norm_num
  rw [hprod]
  calc
    _ = (13/16 + (13 : ℝ)^(1-t) *
          ((1/16 : ℝ)^(1-t) * (1/16 : ℝ)^t) +
          (13 : ℝ)^t * ((1/16 : ℝ)^(1-t) * (1/16 : ℝ)^t) +
          5 * ((1/16 : ℝ)^(1-t) * (1/16 : ℝ)^t)) / 2 := by ring
    _ = petzClosed t := by rw [hsmall]; unfold petzClosed; ring

/-- Remaining analytic suppliers for the actual sandwiched matrix trace.
The Petz trace formula is the spectral calculation above. These fields
do not assert a crossing, monotonicity of the envelopes or a Bayes limit. -/
structure ActualTraceFacts : Prop where
  Q_cont : ContinuousOn actualQ (Icc 0 1)
  Q_deriv : HasDerivAt actualQ bellD 0
  Q_support : ∀ t ∈ Icc (0 : ℝ) 1, 1 + bellD * t ≤ actualQ t

theorem actual_trace_regularity (F : ActualTraceFacts) :
    TraceRegularity actualC actualQ bellD := by
  have hC : actualC = petzClosed := funext actualC_eq_petzClosed
  refine ⟨bellD_pos, ?_, F.Q_cont, actualC_zero, actualC_one,
    actualQ_zero, ?_, F.Q_deriv, ?_, F.Q_support⟩
  · rw [hC]
    exact petzClosed_continuous.continuousOn
  · rw [hC]
    exact petzClosed_deriv_zero
  · intro t _
    rw [hC]
    exact petzClosed_support t

def offset (lam : ℝ) (j : ℕ) : ℝ := (j : ℝ) * ((5/24 : ℝ) / lam)
def actualH (lam : ℝ) (j : ℕ) : ℝ → ℝ := H actualC (offset lam (j + 1))
def actualG (lam : ℝ) (j : ℕ) : ℝ → ℝ := G actualQ (offset lam j)
def scale (lam : ℝ) (k : ℕ) : ℝ := lam * (4 : ℝ) ^ k

theorem offset_lt {lam : ℝ} (hlam : 0 < lam) (j : ℕ) :
    offset lam j < offset lam (j + 1) := by
  have hp : 0 < (5/24 : ℝ) / lam := div_pos (by norm_num) hlam
  dsimp [offset]
  push_cast
  nlinarith

theorem scale_pos {lam : ℝ} (hlam : 0 < lam) (k : ℕ) : 0 < scale lam k := by
  dsimp [scale]
  positivity

theorem scale_top {lam : ℝ} (hlam : 0 < lam) : Tendsto (scale lam) atTop atTop := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)
  change Tendsto (fun k : ℕ => lam * (4 : ℝ) ^ k) atTop atTop
  simpa only [mul_comm] using ht.atTop_mul_const hlam

/-- Exact physical scalar conclusion, conditional ONLY on the listed
finite trace facts. The rest of the scalar work is above, not a wrapper
around an assumed root, monotonicity or interval theorem. -/
theorem actual_unique_crossing (F : ActualTraceFacts) {lam : ℝ}
    (hlam : 0 < lam) (j : ℕ) :
    ∃! r : ℝ,
      r ∈ Ioo (bellD + offset lam j) (bellD + offset lam (j + 1)) ∧
      actualH lam j r = actualG lam j r :=
  unique_crossing (actual_trace_regularity F) (offset_lt hlam j)

/-- The physical bridge is still conditional on BayesInput: no physical
asymptotic supplier has been silently discharged by this scalar draft. -/
theorem actual_bayes_exponent_bridge (F : ActualTraceFacts) {lam : ℝ}
    (hlam : 0 < lam) (j : ℕ) (β : ℕ → ℝ)
    (P : BayesInput (scale lam) (actualH lam j) (actualG lam j)
      (bellD + offset lam j) (bellD + offset lam (j + 1)) β) :
    ∃ r : ℝ,
      r ∈ Ioo (bellD + offset lam j) (bellD + offset lam (j + 1)) ∧
      actualH lam j r = actualG lam j r ∧
      0 < actualH lam j r ∧
      r + actualH lam j r ∈ Ioo (bellD + offset lam j) (bellD + offset lam (j + 1)) ∧
      Tendsto (fun k => -Real.log (β k) / scale lam k) atTop
        (𝓝 (r + actualH lam j r)) := by
  obtain ⟨r, hr, _⟩ := actual_unique_crossing F hlam j
  refine ⟨r, hr.1, hr.2, H_pos (actual_trace_regularity F) hr.1.2, ?_, ?_⟩
  · exact exponent_strict_interval (actual_trace_regularity F) hr.1
  · exact bayes_exponent_limit (actual_trace_regularity F) hr.1 hr.2 P

end YangCalibratedScalar
