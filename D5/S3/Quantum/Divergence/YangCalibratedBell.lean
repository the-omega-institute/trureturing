/- GID: D5/S3/Quantum/Divergence/YangCalibratedBell
   generality: I
   mirror-B: D5/B/S3/Quantum/Divergence/YangCalibratedBell
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Faithful noncommuting Bell transforms for the calibrated scalar problem. -/

import D5.S3.Estimation.ErrorExponents.AttainedEnvelopeCrossing
import D5.S3.Quantum.Matrix.TwoPointFunctionalCalculus
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! The faithful noncommuting Bell pair and its Petz and sandwiched trace formulas. -/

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

private theorem rho_rpow_selfAdjoint (s : ℝ) :
    IsSelfAdjoint (CFC.rpow rho s) := by
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real rho_nonneg]
  exact IsSelfAdjoint.cfc

private theorem rho_rpow_posDef (s : ℝ) :
    (CFC.rpow rho s).PosDef := by
  exact Matrix.IsStrictlyPositive.posDef
    (IsStrictlyPositive.rpow rho s rho_posDef.isStrictlyPositive)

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

private theorem sandwich_posDef (t : ℝ) :
    (sandwich t).PosDef := by
  let R := CFC.rpow rho (-t / (2 * (1 + t)))
  have hR : IsUnit R := (rho_rpow_posDef _).isUnit
  have hRstar : star R = R := rho_rpow_selfAdjoint _
  have hp := (Matrix.IsUnit.posDef_star_right_conjugate_iff hR).2 tau_posDef
  simpa only [sandwich, hRstar] using hp

private def sandwichPower (a t : ℝ) : ℝ := a ^ (-t / (1 + t))

private def activeTrace (t : ℝ) : ℝ :=
  (7/16) * (sandwichPower (13/16) t + sandwichPower (1/16) t)

private def activeDet (t : ℝ) : ℝ :=
  (13/256) * sandwichPower (13/16) t * sandwichPower (1/16) t

private def activeDisc (t : ℝ) : ℝ := activeTrace t ^ 2 - 4 * activeDet t

/-- The larger active eigenvalue of the literal Bell sandwich. -/
private def sandwichUpper (t : ℝ) : ℝ := (activeTrace t + Real.sqrt (activeDisc t)) / 2

/-- The smaller active eigenvalue of the literal Bell sandwich. -/
private def sandwichLower (t : ℝ) : ℝ := (activeTrace t - Real.sqrt (activeDisc t)) / 2

private theorem sandwichPower_pos (t : ℝ) {a : ℝ} (ha : 0 < a) :
    0 < sandwichPower a t := Real.rpow_pos_of_pos ha _

private theorem activeDisc_pos (t : ℝ) : 0 < activeDisc t := by
  have hx := sandwichPower_pos t (by norm_num : (0 : ℝ) < 13/16)
  have hy := sandwichPower_pos t (by norm_num : (0 : ℝ) < 1/16)
  have hxy := mul_pos hx hy
  have hs := sq_nonneg (sandwichPower (13/16) t - sandwichPower (1/16) t)
  dsimp [activeDisc, activeTrace, activeDet]
  nlinarith

private theorem active_roots (t : ℝ) :
    sandwichUpper t + sandwichLower t = activeTrace t ∧
    sandwichUpper t * sandwichLower t = activeDet t := by
  have hs : Real.sqrt (activeDisc t)^2 = activeTrace t^2 - 4 * activeDet t :=
    Real.sq_sqrt (activeDisc_pos t).le
  dsimp [sandwichUpper, sandwichLower]
  constructor
  · ring
  · nlinarith only [hs]

private theorem active_roots_pos (t : ℝ) :
    0 < sandwichLower t ∧ sandwichLower t < sandwichUpper t := by
  have hx := sandwichPower_pos t (by norm_num : (0 : ℝ) < 13/16)
  have hy := sandwichPower_pos t (by norm_num : (0 : ℝ) < 1/16)
  have htr : 0 < activeTrace t := by dsimp [activeTrace]; positivity
  have hdet : 0 < activeDet t := by dsimp [activeDet]; positivity
  have hs := Real.sqrt_pos.2 (activeDisc_pos t)
  have hsq : Real.sqrt (activeDisc t)^2 = activeTrace t^2 - 4 * activeDet t :=
    Real.sq_sqrt (activeDisc_pos t).le
  have hlt : Real.sqrt (activeDisc t) < activeTrace t := by
    nlinarith
  dsimp [sandwichLower, sandwichUpper]
  constructor <;> linarith

private def activeBlock (u v : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(7/32 : ℝ) * (u^2 + v^2),
       ((3/8 : ℝ) * (u*v) : ℂ) - ((7/32 : ℝ) * (u^2-v^2) : ℂ) * Complex.I;
     ((3/8 : ℝ) * (u*v) : ℂ) + ((7/32 : ℝ) * (u^2-v^2) : ℂ) * Complex.I,
       (7/32 : ℝ) * (u^2 + v^2)]

private def bellOrder : Fin 2 ⊕ Fin 2 ≃ Fin 4 :=
  finSumFinEquiv.trans (Equiv.swap (1 : Fin 4) 3)

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1000000 in
-- Entrywise multiplication retains both real powers and the relative complex phase.
private theorem sandwich_blocks (t : ℝ) :
    let q := -t / (2 * (1 + t))
    Matrix.reindex bellOrder.symm bellOrder.symm (sandwich t) =
      Matrix.fromBlocks (activeBlock ((13/16 : ℝ)^q) ((1/16 : ℝ)^q)) 0 0
        (Matrix.diagonal fun _ : Fin 2 => (((1/16 : ℝ) * ((1/16 : ℝ)^q)^2 : ℝ) : ℂ)) := by
  dsimp only
  have h0 : bellOrder (.inl 0) = 0 := by decide
  have h1 : bellOrder (.inl 1) = 3 := by decide
  have h2 : bellOrder (.inr 0) = 2 := by decide
  have h3 : bellOrder (.inr 1) = 1 := by decide
  rw [sandwich, rho_rpow]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.reindex_apply, Matrix.submatrix_apply, h0, h1, h2, h3,
      activeBlock, tau, bellInvolution, bellVector, Matrix.vecMulVec,
      Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply,
      RCLike.real_smul_eq_coe_mul, Matrix.fromBlocks, Matrix.diagonal, Complex.ext_iff,
      Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow]
    <;> (try constructor) <;> ring

private theorem half_power_sq (a t : ℝ) (ha : 0 < a) :
    (a ^ (-t / (2 * (1 + t)))) ^ 2 = sandwichPower a t := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha.le]
  congr 1
  dsimp [sandwichPower]
  rw [mul_comm (2 : ℝ) (1+t), div_mul_eq_div_div,
    div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

open Polynomial in
private theorem activeBlock_charpoly (t : ℝ) :
    let q := -t / (2 * (1+t))
    (activeBlock ((13/16 : ℝ)^q) ((1/16 : ℝ)^q)).charpoly =
      (X - C (sandwichUpper t : ℂ)) * (X - C (sandwichLower t : ℂ)) := by
  dsimp only
  have htr : (activeBlock ((13/16 : ℝ)^(-t/(2*(1+t))))
      ((1/16 : ℝ)^(-t/(2*(1+t))))).trace = (activeTrace t : ℂ) := by
    simp only [activeBlock, Matrix.trace_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_cast
    rw [half_power_sq _ _ (by norm_num), half_power_sq _ _ (by norm_num)]
    dsimp [activeTrace]
    ring
  have hdet : (activeBlock ((13/16 : ℝ)^(-t/(2*(1+t))))
      ((1/16 : ℝ)^(-t/(2*(1+t))))).det = (activeDet t : ℂ) := by
    simp only [activeBlock, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    apply Complex.ext
    · norm_num [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow]
      have hx := half_power_sq (13/16) t (by norm_num)
      have hy := half_power_sq (1/16) t (by norm_num)
      dsimp [activeDet]
      rw [← hx, ← hy]
      ring
    · norm_num [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_pow]
      ring
  rw [Matrix.charpoly_fin_two, htr, hdet, ← (active_roots t).1, ← (active_roots t).2]
  push_cast
  simp only [map_add, map_mul]
  ring

private def sandwichValues (t : ℝ) : Fin 4 → ℝ :=
  fun i => Sum.elim (![sandwichUpper t, sandwichLower t] : Fin 2 → ℝ)
    (fun _ : Fin 2 => (1/16) * sandwichPower (1/16) t) (bellOrder.symm i)

open Polynomial in
private theorem sandwich_charpoly (t : ℝ) :
    (sandwich t).charpoly = ∏ i : Fin 4, (X - C (sandwichValues t i : ℂ)) := by
  rw [← Matrix.charpoly_reindex bellOrder.symm, sandwich_blocks,
    Matrix.charpoly_fromBlocks_zero₁₂, activeBlock_charpoly, Matrix.charpoly_diagonal]
  rw [← Equiv.prod_comp bellOrder (fun i => X - C (sandwichValues t i : ℂ))]
  simp only [sandwichValues, Equiv.symm_apply_apply, Fintype.prod_sum_type,
    Sum.elim_inl, Sum.elim_inr, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [half_power_sq _ _ (by norm_num)]

def actualQ (t : ℝ) : ℝ :=
  (Matrix.trace (CFC.rpow (sandwich t) (1 + t))).re

private theorem actualQ_spectral_raw (t : ℝ) :
    actualQ t = sandwichUpper t ^ (1+t) + sandwichLower t ^ (1+t) +
      2 * ((1/16 : ℝ) * sandwichPower (1/16) t) ^ (1+t) := by
  let hA := (sandwich_posDef t).isHermitian
  have hroots := hA.roots_charpoly_eq_eigenvalues
  rw [sandwich_charpoly, Polynomial.roots_prod] at hroots
  · have hsum := congrArg
      (fun s : Multiset ℂ => (s.map (fun z => z.re ^ (1+t))).sum) hroots
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton,
      Multiset.map_map, Function.comp_apply, Complex.ofReal_re,
      RCLike.ofReal_eq_complex_ofReal] at hsum
    have htrace : actualQ t = ∑ i : Fin 4, hA.eigenvalues i ^ (1+t) := by
      rw [actualQ, CFC.rpow_eq_pow,
        CFC.rpow_eq_cfc_real (sandwich_posDef t).posSemidef.nonneg,
        hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
        Matrix.trace_mul_cycle]
      simp
    rw [htrace]
    change (∑ i : Fin 4, hA.eigenvalues i ^ (1+t)) =
      sandwichUpper t ^ (1+t) + sandwichLower t ^ (1+t) + _
    have heq : (∑ i : Fin 4, hA.eigenvalues i ^ (1+t)) =
        ∑ i : Fin 4, sandwichValues t i ^ (1+t) := by
      exact hsum.symm
    rw [heq, ← Equiv.sum_comp bellOrder (fun i => sandwichValues t i ^ (1+t))]
    simp only [sandwichValues, Equiv.symm_apply_apply, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _

/-- Exact trace reduction with the relative Bell eigenframe retained. -/
private theorem actualQ_spectral {t : ℝ} (ht : -1 < t) :
    actualQ t = sandwichUpper t ^ (1+t) + sandwichLower t ^ (1+t) + 1/8 := by
  have hspec : ((1/16 : ℝ) * sandwichPower (1/16) t) ^ (1+t) = 1/16 := by
    have hp : (0 : ℝ) < 1/16 := by norm_num
    rw [sandwichPower]
    conv_lhs => enter [1, 1]; rw [← Real.rpow_one (1/16 : ℝ)]
    rw [← Real.rpow_add hp, ← Real.rpow_mul hp.le]
    rw [show (1 + -t / (1+t)) * (1+t) = 1 by
      field_simp [ne_of_gt (show 0 < 1+t by linarith)]; ring]
    exact Real.rpow_one _
  rw [actualQ_spectral_raw, hspec]
  ring

theorem actualQ_zero : actualQ 0 = 1 := by
  have hs : sandwich 0 = tau := by
    simp [sandwich, CFC.rpow_zero rho rho_nonneg]
  simp [actualQ, hs, CFC.rpow_one tau tau_nonneg, trace_tau]

def bellD : ℝ := (3/8) * Real.log 13

private theorem sandwichPower_continuousOn {a : ℝ} (ha : 0 < a) :
    ContinuousOn (sandwichPower a) (Ioi (-1)) := by
  have he : ContinuousOn (fun t : ℝ => -t / (1+t)) (Ioi (-1)) :=
    continuousOn_id.neg.div (continuousOn_const.add continuousOn_id)
      (fun t ht => ne_of_gt (by change -1 < t at ht; linarith))
  exact continuousOn_const.rpow he (fun _ _ => Or.inl ha.ne')

private theorem activeTrace_continuousOn : ContinuousOn activeTrace (Ioi (-1)) := by
  exact continuousOn_const.mul
    ((sandwichPower_continuousOn (by norm_num : (0 : ℝ) < 13/16)).add
      (sandwichPower_continuousOn (by norm_num : (0 : ℝ) < 1/16)))

private theorem activeDet_continuousOn : ContinuousOn activeDet (Ioi (-1)) := by
  exact (continuousOn_const.mul
    (sandwichPower_continuousOn (by norm_num : (0 : ℝ) < 13/16))).mul
      (sandwichPower_continuousOn (by norm_num : (0 : ℝ) < 1/16))

private theorem activeDisc_continuousOn : ContinuousOn activeDisc (Ioi (-1)) :=
  activeTrace_continuousOn.pow 2 |>.sub (continuousOn_const.mul activeDet_continuousOn)

private theorem sandwichUpper_continuousOn : ContinuousOn sandwichUpper (Ioi (-1)) :=
  (activeTrace_continuousOn.add activeDisc_continuousOn.sqrt).div_const 2

private theorem sandwichLower_continuousOn : ContinuousOn sandwichLower (Ioi (-1)) :=
  (activeTrace_continuousOn.sub activeDisc_continuousOn.sqrt).div_const 2

/-- Continuity of the actual sandwiched trace on its smooth real domain. -/
private theorem actualQ_continuousOn : ContinuousOn actualQ (Ioi (-1)) := by
  have hp : ContinuousOn (fun t : ℝ => 1+t) (Ioi (-1)) :=
    continuousOn_const.add continuousOn_id
  have hu := sandwichUpper_continuousOn.rpow hp
    (fun t _ => Or.inl (lt_trans (active_roots_pos t).1 (active_roots_pos t).2).ne')
  have hl := sandwichLower_continuousOn.rpow hp
    (fun t _ => Or.inl (active_roots_pos t).1.ne')
  exact (hu.add hl |>.add (continuousOn_const (c := (1/8 : ℝ)))).congr
    (fun t ht => actualQ_spectral ht)

private theorem sandwichPower_deriv_zero {a : ℝ} (ha : 0 < a) :
    HasDerivAt (sandwichPower a) (-Real.log a) 0 := by
  have he := (hasDerivAt_id (0 : ℝ)).neg.div
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ))) (by norm_num)
  convert HasDerivAt.const_rpow ha he using 1
  · rfl
  · norm_num

private theorem activeTrace_deriv_zero : HasDerivAt activeTrace
    (-(7/16) * (Real.log (13/16) + Real.log (1/16))) 0 := by
  convert ((sandwichPower_deriv_zero (by norm_num : (0 : ℝ) < 13/16)).add
    (sandwichPower_deriv_zero (by norm_num : (0 : ℝ) < 1/16))).const_mul (7/16) using 1
  · rfl
  · ring

private theorem active_roots_zero : sandwichUpper 0 = 13/16 ∧ sandwichLower 0 = 1/16 := by
  norm_num [sandwichUpper, sandwichLower, activeDisc, activeTrace, activeDet, sandwichPower,
    show Real.sqrt (9/16) = 3/4 by norm_num]

private theorem active_roots_differentiable_zero :
    DifferentiableAt ℝ sandwichUpper 0 ∧ DifferentiableAt ℝ sandwichLower 0 := by
  have hx := (sandwichPower_deriv_zero (by norm_num : (0 : ℝ) < 13/16)).differentiableAt
  have hy := (sandwichPower_deriv_zero (by norm_num : (0 : ℝ) < 1/16)).differentiableAt
  have hd : DifferentiableAt ℝ activeDet 0 :=
    (differentiableAt_const (13/256 : ℝ) |>.mul hx).mul hy
  have hdisc : DifferentiableAt ℝ activeDisc 0 :=
    activeTrace_deriv_zero.differentiableAt.pow 2 |>.sub (differentiableAt_const (4 : ℝ) |>.mul hd)
  have hs := hdisc.sqrt (activeDisc_pos 0).ne'
  exact ⟨(activeTrace_deriv_zero.differentiableAt.add hs).div_const 2,
    (activeTrace_deriv_zero.differentiableAt.sub hs).div_const 2⟩

/-- The derivative is computed from the same literal noncommuting trace. -/
private theorem actualQ_deriv_zero : HasDerivAt actualQ bellD 0 := by
  obtain ⟨hu, hl⟩ := active_roots_differentiable_zero
  have hsum := (hu.hasDerivAt.add hl.hasDerivAt).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (fun t => (active_roots t).1.symm))
  have hder : deriv sandwichUpper 0 + deriv sandwichLower 0 =
      -(7/16) * (Real.log (13/16) + Real.log (1/16)) :=
    hsum.unique activeTrace_deriv_zero
  have hpowU := hu.hasDerivAt.rpow
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ)))
    (by rw [active_roots_zero.1]; norm_num)
  have hpowL := hl.hasDerivAt.rpow
    ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).add (hasDerivAt_id (0 : ℝ)))
    (by rw [active_roots_zero.2]; norm_num)
  have hfull := (hpowU.add hpowL).add_const (1/8)
  have hlocal : actualQ =ᶠ[𝓝 0] (fun t =>
      sandwichUpper t ^ (1+t) + sandwichLower t ^ (1+t) + 1/8) := by
    filter_upwards [Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
    exact actualQ_spectral ht
  have hlog : Real.log (13/16 : ℝ) - Real.log (1/16 : ℝ) = Real.log 13 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  convert hfull.congr_of_eventuallyEq hlocal using 1
  norm_num [active_roots_zero.1, active_roots_zero.2, bellD]
  nlinarith [hder, hlog]

private theorem convex_pair_power {l u a b p : ℝ}
    (hl : 0 ≤ l) (hlu : l < u) (hla : l ≤ a) (hau : a ≤ u)
    (hsum : a+b = l+u) (hp : 1 ≤ p) :
    a^p + b^p ≤ l^p + u^p := by
  let w := (u-a)/(u-l)
  let v := (a-l)/(u-l)
  have hd : 0 < u-l := sub_pos.mpr hlu
  have hw : 0 ≤ w := div_nonneg (sub_nonneg.mpr hau) hd.le
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hla) hd.le
  have hsumw : w+v = 1 := by dsimp [w,v]; field_simp; ring
  have ha : w*l+v*u = a := by dsimp [w,v]; field_simp; ring
  have hb : v*l+w*u = b := by
    dsimp [w,v]
    field_simp [hd.ne']
    nlinarith [hsum]
  have hc := convexOn_rpow hp
  have h1 := hc.2 hl (le_trans hl hlu.le) hw hv hsumw
  have h2 := hc.2 hl (le_trans hl hlu.le) hv hw (by linarith : v+w=1)
  simp only [smul_eq_mul] at h1 h2
  rw [ha] at h1
  rw [hb] at h2
  calc
    _ ≤ (w*l^p+v*u^p)+(v*l^p+w*u^p) := add_le_add h1 h2
    _ = (w+v) * (l^p+u^p) := by ring
    _ = _ := by rw [hsumw, one_mul]

private def activeMean (t : ℝ) : ℝ :=
  (sandwichPower (13/16) t + sandwichPower (1/16) t) / 2

private theorem activeMean_pos (t : ℝ) : 0 < activeMean t := by
  have hx := sandwichPower_pos t (by norm_num : (0 : ℝ) < 13/16)
  have hy := sandwichPower_pos t (by norm_num : (0 : ℝ) < 1/16)
  dsimp [activeMean]
  positivity

private theorem active_power_lower {t : ℝ} (ht : 0 ≤ t) :
    ((13/16 : ℝ) * activeMean t) ^ (1+t) +
      ((1/16 : ℝ) * activeMean t) ^ (1+t) ≤
        sandwichUpper t ^ (1+t) + sandwichLower t ^ (1+t) := by
  have hm := activeMean_pos t
  have hsq : Real.sqrt (activeDisc t)^2 = activeTrace t^2 - 4 * activeDet t :=
    Real.sq_sqrt (activeDisc_pos t).le
  have hnonneg := Real.sqrt_nonneg (activeDisc t)
  have hdis : (3/4) * activeMean t ≤ Real.sqrt (activeDisc t) := by
    have hs := sq_nonneg (sandwichPower (13/16) t - sandwichPower (1/16) t)
    have he : activeTrace t^2 - 4*activeDet t - ((3/4)*activeMean t)^2 =
        (13/256) * (sandwichPower (13/16) t - sandwichPower (1/16) t)^2 := by
      dsimp [activeTrace, activeDet, activeMean]
      ring
    nlinarith
  have htr : activeTrace t = (7/8) * activeMean t := by
    dsimp [activeTrace, activeMean]; ring
  have hlo : sandwichLower t ≤ (13/16) * activeMean t := by
    dsimp [sandwichLower]; rw [htr]; nlinarith
  have hup : (13/16) * activeMean t ≤ sandwichUpper t := by
    dsimp [sandwichUpper]; rw [htr]; nlinarith
  have he := convex_pair_power (active_roots_pos t).1.le (active_roots_pos t).2
    hlo hup (by rw [add_comm (sandwichLower t), (active_roots t).1, htr]; ring :
      (13/16) * activeMean t + (1/16) * activeMean t = sandwichLower t + sandwichUpper t)
    (by linarith : 1 ≤ 1+t)
  linarith only [he]

private def geometricMean (t : ℝ) : ℝ :=
  Real.exp ((-t/(1+t)) * (Real.log (13/16) + Real.log (1/16)) / 2)

private theorem geometricMean_le (t : ℝ) : geometricMean t ≤ activeMean t := by
  have h := convexOn_exp.2 (mem_univ (-t/(1+t) * Real.log (13/16)))
    (mem_univ (-t/(1+t) * Real.log (1/16)))
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ)+1/2=1)
  dsimp [geometricMean, activeMean, sandwichPower]
  rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos (by norm_num)]
  simp only [smul_eq_mul] at h
  convert h using 1 <;> congr 1 <;> ring

private theorem geometric_power (a t : ℝ) (ha : 0 < a) (ht : -1 < t) :
    (a * geometricMean t) ^ (1+t) =
      a * Real.exp (t * (Real.log a -
        (Real.log (13/16) + Real.log (1/16))/2)) := by
  have hg : 0 < geometricMean t := Real.exp_pos _
  rw [Real.rpow_def_of_pos (mul_pos ha hg), Real.log_mul ha.ne' hg.ne',
    geometricMean, Real.log_exp]
  nth_rw 2 [← Real.exp_log ha]
  rw [← Real.exp_add]
  congr 1
  field_simp [ne_of_gt (show 0 < 1+t by linarith)]
  ring

/-- The support line follows from the actual active spectrum and scalar convexity. -/
private theorem actualQ_support {t : ℝ} (ht : 0 ≤ t) : 1 + bellD * t ≤ actualQ t := by
  have ht' : -1 < t := by linarith
  have hg : 0 ≤ geometricMean t := (Real.exp_pos _).le
  have hU := Real.rpow_le_rpow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 13/16) hg)
    (mul_le_mul_of_nonneg_left (geometricMean_le t) (by norm_num : (0 : ℝ) ≤ 13/16))
    (by linarith : 0 ≤ 1+t)
  have hL := Real.rpow_le_rpow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1/16) hg)
    (mul_le_mul_of_nonneg_left (geometricMean_le t) (by norm_num : (0 : ℝ) ≤ 1/16))
    (by linarith : 0 ≤ 1+t)
  rw [geometric_power _ _ (by norm_num) ht'] at hU hL
  have hlog : Real.log (13/16 : ℝ) - Real.log (1/16 : ℝ) = Real.log 13 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hExpU := Real.add_one_le_exp
    (t * (Real.log (13/16) - (Real.log (13/16) + Real.log (1/16))/2))
  have hExpL := Real.add_one_le_exp
    (t * (Real.log (1/16) - (Real.log (13/16) + Real.log (1/16))/2))
  have hpow := active_power_lower ht
  rw [actualQ_spectral ht']
  dsimp [bellD]
  nlinarith [hU, hL, hpow, hExpU, hExpL, hlog]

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

/-- Analytic properties of the actual sandwiched matrix trace. -/
structure ActualTraceFacts : Prop where
  Q_cont : ContinuousOn actualQ (Icc 0 1)
  Q_deriv : HasDerivAt actualQ bellD 0
  Q_support : ∀ t ∈ Icc (0 : ℝ) 1, 1 + bellD * t ≤ actualQ t

/-- All three properties are supplied by the actual noncommuting matrix calculation. -/
private def actualTraceFacts : ActualTraceFacts where
  Q_cont := actualQ_continuousOn.mono (fun t ht => by
    change -1 < t
    linarith [ht.1])
  Q_deriv := actualQ_deriv_zero
  Q_support := fun t ht => actualQ_support ht.1

theorem actual_trace_regularity :
    TraceRegularity actualC actualQ bellD := by
  have hC : actualC = petzClosed := funext actualC_eq_petzClosed
  refine ⟨bellD_pos, ?_, actualTraceFacts.Q_cont, actualC_zero, actualC_one,
    actualQ_zero, ?_, actualTraceFacts.Q_deriv, ?_, actualTraceFacts.Q_support⟩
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

/-- The actual scalar envelopes have a unique crossing. -/
theorem actual_unique_crossing {lam : ℝ}
    (hlam : 0 < lam) (j : ℕ) :
    ∃! r : ℝ,
      r ∈ Ioo (bellD + offset lam j) (bellD + offset lam (j + 1)) ∧
      actualH lam j r = actualG lam j r :=
  unique_crossing actual_trace_regularity (offset_lt hlam j)

/-- The physical bridge is still conditional on BayesInput: no physical
asymptotic supplier has been silently discharged by this scalar draft. -/
theorem actual_bayes_exponent_bridge {lam : ℝ}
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
  obtain ⟨r, hr, _⟩ := actual_unique_crossing hlam j
  refine ⟨r, hr.1, hr.2, H_pos actual_trace_regularity hr.1.2, ?_, ?_⟩
  · exact exponent_strict_interval actual_trace_regularity hr.1
  · exact bayes_exponent_limit actual_trace_regularity hr.1 hr.2 P

end YangCalibratedScalar
