/- GID: D5/S3/Quantum/AURICOmega/HopfTransport/PhaseAverageChannel
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/HopfTransport/PhaseAverageChannel
   mirror-E: none(waiver:kernel-checked-transport-and-channel)
   anchors: []
   utility: none
   digest: The uniform right-phase Hopf average is depolarizing with a sharp Choi threshold. -/

import D5.S3.Quantum.AURICOmega.QuaternionRayKernel
import D5.S3.Quantum.Foundation.FiniteKrausRepresentation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic

/-!
The new calculation connects right-phase preparation in the fixed-axis Hopf map to the
qubit depolarizer used in the experimental comparison under trureturing-requests #1717.

The full-turn average follows from the axial component and two oscillating transverse
components. The input spinor identification and Choi criterion are the existing library
interfaces. The Bell eigenvectors establish the closed threshold including its endpoint.
-/

open scoped Quaternion BigOperators ComplexOrder MatrixOrder
open Matrix

set_option autoImplicit false
noncomputable section

namespace D5.S3.Quantum.AURICOmega.HopfTransport.PhaseAverageChannel

open D5.S3.Quantum.AURICOmega.QuaternionComparisonModel (unitI)
open D5.S3.Quantum.AURICOmega.QuaternionRayKernel (hopf spinor rayKernel_eq_bornProbability_spinor)

private abbrev axis : ℍ[ℝ] := (unitI : ℍ[ℝ])
private def adj (q x : ℍ[ℝ]) : ℍ[ℝ] := q * x * star q

private lemma adj_mul (q p x : ℍ[ℝ]) :
    adj (q * p) x = adj q (adj p x) := by
  simp only [adj, star_mul, mul_assoc]

private lemma adj_add (q x y : ℍ[ℝ]) : adj q (x + y) = adj q x + adj q y := by
  simp only [adj, mul_add, add_mul]

private lemma adj_sub (q x y : ℍ[ℝ]) : adj q (x - y) = adj q x - adj q y := by
  simp only [adj, mul_sub, sub_mul]

private lemma adj_smul (q x : ℍ[ℝ]) (c : ℝ) :
    adj q (c • x) = c • adj q x := by
  simp only [adj, mul_smul_comm, smul_mul_assoc]

private lemma adj_re (q x : ℍ[ℝ]) : (adj q x).re = Quaternion.normSq q * x.re := by
  simp only [adj, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star, Quaternion.normSq_def']
  ring

private lemma adj_norm (q x : ℍ[ℝ]) (h : Quaternion.normSq q = 1) :
    Quaternion.normSq (adj q x) = Quaternion.normSq x := by
  simp [adj, map_mul, Quaternion.normSq_star, h]

private lemma phase_pair (v : ℍ[ℝ]) (h : v.re = 0) :
    v + adj axis v = (2 * v.imI) • axis := by
  ext <;> simp [adj, axis, unitI, h]; ring

private lemma phase_gap (v : ℍ[ℝ]) (hr : v.re = 0) (hn : Quaternion.normSq v = 1) :
    Quaternion.normSq (v - adj axis v) = 4 * (1 - v.imI ^ 2) := by
  simp [Quaternion.normSq_def', adj, axis, unitI, hr] at hn ⊢
  nlinarith

private theorem half_phase_mean_and_gap (L R q : ℍ[ℝ])
    (hL : Quaternion.normSq L = 1) (hR : Quaternion.normSq R = 1)
    (hq : Quaternion.normSq q = 1) :
    let c := (adj (star R) axis).imI
    let x := adj (L*q*star R) axis
    let y := adj (L*(q*axis)*star R) axis
    (1/2 : ℝ) • (x+y) = c • adj L (adj q axis) ∧
      Quaternion.normSq (x-y) = 4*(1-c^2) := by
  dsimp
  let v := adj (star R) axis
  have hvre : v.re = 0 := by simp [v, adj_re, axis, unitI]
  have hvnorm : Quaternion.normSq v = 1 := by
    rw [show v = adj (star R) axis from rfl, adj_norm]
    · norm_num [axis, unitI, Quaternion.normSq_def']
    · simpa [Quaternion.normSq_star] using hR
  rw [adj_mul (L*q), ← mul_assoc L q axis, adj_mul (L*q*axis), adj_mul (L*q)]
  change (1/2 : ℝ) • (adj (L*q) v + adj (L*q) (adj axis v))
      = v.imI • adj L (adj q axis) ∧
    Quaternion.normSq (adj (L*q) v - adj (L*q) (adj axis v)) = 4*(1-v.imI^2)
  constructor
  · rw [← adj_add, phase_pair v hvre, adj_smul, smul_smul, adj_mul]
    congr 1
    ring
  · rw [← adj_sub, adj_norm, phase_gap v hvre hvnorm]
    simp [map_mul, hL, hq]

private lemma norm_unit (q : unitary ℍ[ℝ]) : Quaternion.normSq (q : ℍ[ℝ]) = 1 := by
  rw [Quaternion.normSq_eq_norm_mul_self, CStarRing.norm_coe_unitary, one_mul]

private theorem hopf_half_phase_mean_and_gap (L R q : unitary ℍ[ℝ]) :
    let c := (hopf R⁻¹).imI
    let x := hopf (L*q*R⁻¹)
    let y := hopf (L*(q*unitI)*R⁻¹)
    (1/2 : ℝ) • (x+y) = c • adj (L : ℍ[ℝ]) (hopf q) ∧
      Quaternion.normSq (x-y) = 4*(1-c^2) := by
  simpa only [hopf, Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star, adj, star_star] using
    half_phase_mean_and_gap (L : ℍ[ℝ]) (R : ℍ[ℝ]) (q : ℍ[ℝ]) (norm_unit L) (norm_unit R) (norm_unit q)


open MeasureTheory

private def phase (t : ℝ) : ℍ[ℝ] := ⟨Real.cos t, Real.sin t, 0, 0⟩
private def transverse (v : ℍ[ℝ]) : ℍ[ℝ] := ⟨0, 0, v.imJ, v.imK⟩
private def tangent (v : ℍ[ℝ]) : ℍ[ℝ] := ⟨0, 0, -2*v.imK, 2*v.imJ⟩

private lemma adj_phase (v : ℍ[ℝ]) (hv : v.re = 0) (t : ℝ) :
    adj (phase t) v = v.imI • axis + (Real.cos t ^ 2 - Real.sin t ^ 2) • transverse v
      + (Real.sin t * Real.cos t) • tangent v := by
  have ht := Real.sin_sq_add_cos_sq t
  ext <;> simp [adj, phase, axis, unitI, transverse, tangent, hv] <;> nlinarith [congrArg (fun x : ℝ => x * v.imI) ht]

private lemma integral_adj_phase (v : ℍ[ℝ]) (hv : v.re = 0) :
    (∫ t in (0 : ℝ)..(2*Real.pi), adj (phase t) v) = (2*Real.pi) • (v.imI • axis) := by
  have h1 : IntervalIntegrable (fun t : ℝ => (Real.cos t ^ 2 - Real.sin t ^ 2) • transverse v)
      volume 0 (2*Real.pi) := (by fun_prop : Continuous _).intervalIntegrable ..
  have h2 : IntervalIntegrable (fun t : ℝ => (Real.sin t * Real.cos t) • tangent v)
      volume 0 (2*Real.pi) := (by fun_prop : Continuous _).intervalIntegrable ..
  have hcos : IntervalIntegrable (fun t : ℝ => Real.cos t ^ 2) volume 0 (2*Real.pi) :=
    (by fun_prop : Continuous _).intervalIntegrable ..
  have hsin : IntervalIntegrable (fun t : ℝ => Real.sin t ^ 2) volume 0 (2*Real.pi) :=
    (by fun_prop : Continuous _).intervalIntegrable ..
  simp only [adj_phase v hv]
  rw [intervalIntegral.integral_add (intervalIntegrable_const.add h1) h2,
    intervalIntegral.integral_add intervalIntegrable_const h1, intervalIntegral.integral_const,
    intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
    intervalIntegral.integral_sub hcos hsin, integral_cos_sq, integral_sin_sq, integral_sin_mul_cos₁]
  simp [Real.sin_two_pi, Real.cos_two_pi]

private def adjLinear (q : ℍ[ℝ]) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
  (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] q (star q))

private theorem uniform_phase_average (L R q : ℍ[ℝ]) :
    let c := (adj (star R) axis).imI
    (2*Real.pi)⁻¹ • (∫ t in (0 : ℝ)..(2*Real.pi), adj (L * (q * phase t) * star R) axis)
      = c • adj L (adj q axis) := by
  dsimp
  let v := adj (star R) axis
  have hv : v.re = 0 := by simp [v, adj_re, axis, unitI]
  have h : IntervalIntegrable (fun t : ℝ => adj (phase t) v) volume 0 (2*Real.pi) := by
    simp only [adj_phase v hv]
    exact (by fun_prop : Continuous _).intervalIntegrable ..
  simp only [← mul_assoc L q, adj_mul (L*q*phase _), adj_mul (L*q)]
  change (2*Real.pi)⁻¹ • (∫ t in (0 : ℝ)..(2*Real.pi), adjLinear (L*q) (adj (phase t) v)) = _
  rw [(adjLinear (L*q)).intervalIntegral_comp_comm h, integral_adj_phase v hv, map_smul, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul, map_smul]
  exact congrArg (fun x : ℍ[ℝ] => v.imI • x) (adj_mul L q axis)


open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf (MatrixMap)
open D5.S3.Quantum.Foundation.FiniteKrausChannel.PhyslibLeaf.MatrixMap
open D5.S3.Quantum.Information.ActualPureQubitCostInfimum (bloch blochLinear)

private abbrev Ix := Fin 2 × Fin 2
private def phi : Ix → ℂ := fun (i,j) => if i = j then 1 else 0
private def phiMinus : Ix → ℂ := fun (i,j) =>
  if i = j then if i = 0 then 1 else -1 else 0
private def psiPlus : Ix → ℂ := fun (i,j) => if i = j then 0 else 1
private def psiMinus : Ix → ℂ := fun (i,j) =>
  if i = j then 0 else if i = 0 then 1 else -1
private def projector (v : Ix → ℂ) : Matrix Ix Ix ℂ := vecMulVec v (star v)
private def unnormalizedChoi (c : ℝ) : Matrix Ix Ix ℂ :=
  c • projector phi + ((1 - c) / 2) • (1 : Matrix Ix Ix ℂ)

private lemma bell_resolution :
    projector phi + projector phiMinus + projector psiPlus + projector psiMinus
      = (2 : ℝ) • (1 : Matrix Ix Ix ℂ) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [projector, phi, phiMinus, psiPlus, psiMinus, vecMulVec, Matrix.one_apply]

private lemma bell_decomposition (c : ℝ) :
    unnormalizedChoi c = ((1 + 3*c)/4) • projector phi +
      ((1-c)/4) • projector phiMinus +
      ((1-c)/4) • projector psiPlus +
      ((1-c)/4) • projector psiMinus := by
  have hc : ((1 - c) / 2) • (1 : Matrix Ix Ix ℂ) =
      ((1-c)/4) • (projector phi + projector phiMinus + projector psiPlus + projector psiMinus) := by
    rw [bell_resolution, smul_smul]
    congr 1
    ring
  rw [unnormalizedChoi,hc]
  module

private lemma off_diag (c : ℝ) :
    (unnormalizedChoi c) (0,1) (0,1) = ((1 - (c : ℂ)) / 2) := by
  simp [unnormalizedChoi, projector, phi, vecMulVec,
    Complex.real_smul, Complex.ofReal_div]

private lemma phi_form (c : ℝ) :
    star phi ⬝ᵥ (unnormalizedChoi c *ᵥ phi) = (1 + 3 * (c : ℂ)) := by
  simp [unnormalizedChoi, projector, phi, vecMulVec, dotProduct, mulVec,
    Fintype.sum_prod_type, Fin.sum_univ_two, Complex.real_smul,
    Complex.ofReal_div]
  ring

private theorem choi_psd_iff (c : ℝ) :
    (unnormalizedChoi c).PosSemidef ↔ -1/3 ≤ c ∧ c ≤ 1 := by
  constructor
  · intro h
    have hu := h.diag_nonneg (i := (0,1))
    rw [off_diag] at hu
    have hv := h.dotProduct_mulVec_nonneg phi
    rw [phi_form] at hv
    exact ⟨by have := (Complex.nonneg_iff.mp hv).1; norm_num at this; linarith,
      by have := (Complex.nonneg_iff.mp hu).1; norm_num at this; linarith⟩
  · rintro ⟨hl,hu⟩
    rw [bell_decomposition]
    have hp : 0 ≤ (1+3*c)/4 := by linarith
    have hq : 0 ≤ (1-c)/4 := by linarith
    exact ((((posSemidef_vecMulVec_self_star phi).smul hp).add
      ((posSemidef_vecMulVec_self_star phiMinus).smul hq)).add
      ((posSemidef_vecMulVec_self_star psiPlus).smul hq)).add
      ((posSemidef_vecMulVec_self_star psiMinus).smul hq)

private def depol (c : ℝ) : MatrixMap (Fin 2) (Fin 2) ℂ :=
  of_choi_matrix (unnormalizedChoi c)

private lemma choi_depol (c : ℝ) : (depol c).choi_matrix = unnormalizedChoi c := by
  ext ⟨i,p⟩ ⟨j,q⟩
  change ∑ x : Fin 2, ∑ y : Fin 2,
    Matrix.single p q (1 : ℂ) x y * unnormalizedChoi c (i,x) (j,y) = _
  fin_cases p <;> fin_cases q <;> simp +decide [Fin.sum_univ_two, Matrix.single]

private lemma depol_apply (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    depol c A = c • A + ((1-c)/2) • (A.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  ext i j
  change (∑ x : Fin 2, ∑ y : Fin 2, A x y * unnormalizedChoi c (i,x) (j,y)) = _
  fin_cases i <;> fin_cases j <;>
    simp [unnormalizedChoi, projector, phi, vecMulVec,
      Matrix.one_apply, Matrix.trace, Fin.sum_univ_two, Complex.real_smul,
      Complex.ofReal_div] <;> ring

private theorem depol_cp_iff (c : ℝ) : (depol c).IsCompletelyPositive ↔ -1/3 ≤ c ∧ c ≤ 1 := by
  rw [choi_PSD_iff_CP_map, choi_depol, choi_psd_iff]


private def blochCoords (v : ℍ[ℝ]) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![v.imK, v.imJ, v.imI]

private def spinDensity (q : unitary ℍ[ℝ]) : Matrix (Fin 2) (Fin 2) ℂ :=
  let v := (spinor (q : ℍ[ℝ])).ofLp
  vecMulVec v (star v)

private lemma bloch_spinDensity (q : unitary ℍ[ℝ]) :
    bloch (spinDensity q) = blochCoords (hopf q) :=
  (rayKernel_eq_bornProbability_spinor q q).2.1

private lemma blochCoords_smul (c : ℝ) (v : ℍ[ℝ]) :
    blochCoords (c • v) = c • blochCoords v := by
  ext i
  fin_cases i <;> simp [blochCoords]

private lemma bloch_depol (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    bloch (depol c A) = c • bloch A := by
  rw [depol_apply]
  change blochLinear (c • A + ((1-c)/2) • (A.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ))) = _
  rw [map_add, map_smul, map_smul]
  have hzero : blochLinear (A.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0 := by
    change bloch (A.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 0
    ext i
    fin_cases i <;> simp [bloch]
  rw [hzero, smul_zero, add_zero]
  rfl

private lemma trace_depol (c : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    (depol c A).trace = A.trace := by
  rw [depol_apply, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul]
  simp [Matrix.trace_one, Complex.real_smul, Complex.ofReal_div]
  ring

private lemma axial_component_le_one (R : unitary ℍ[ℝ]) : (hopf R⁻¹).imI ≤ 1 := by
  change (adj (↑(R⁻¹) : ℍ[ℝ]) axis).imI ≤ 1
  let v := adj (↑(R⁻¹) : ℍ[ℝ]) axis
  have hnorm : Quaternion.normSq v = 1 := by
    rw [show v = adj (↑(R⁻¹) : ℍ[ℝ]) axis from rfl, adj_norm _ _ (norm_unit R⁻¹)]
    norm_num [axis, unitI, Quaternion.normSq_def']
  rw [Quaternion.normSq_def'] at hnorm
  by_contra! h
  nlinarith [mul_pos (sub_pos.mpr h) (show 0 < v.imI + 1 by linarith),
    sq_nonneg v.re, sq_nonneg v.imJ, sq_nonneg v.imK]

/-- The uniform full-turn mean of the transported fixed-axis Hopf readout. -/
def transportedMean (L R q : unitary ℍ[ℝ]) : ℍ[ℝ] :=
  (2*Real.pi)⁻¹ • (∫ t in (0 : ℝ)..(2*Real.pi),
    adj ((L : ℍ[ℝ]) * ((q : ℍ[ℝ]) * phase t) * star (R : ℍ[ℝ])) axis)

private lemma transportedMean_eq (L R q : unitary ℍ[ℝ]) :
    transportedMean L R q = (hopf R⁻¹).imI • adj (L : ℍ[ℝ]) (hopf q) := by
  simpa only [transportedMean, hopf, ← Unitary.star_eq_inv, Unitary.coe_star, adj, star_star] using
    uniform_phase_average (L : ℍ[ℝ]) (R : ℍ[ℝ]) (q : ℍ[ℝ])

private def bell (k : Fin 4) : Ix → ℂ :=
  ![phi, phiMinus, psiPlus, psiMinus] k

private lemma bell_nonzero (k : Fin 4) : bell k ≠ 0 := by
  intro h
  fin_cases k
  · have := congrFun h (0,0)
    norm_num [bell, phi] at this
  · have := congrFun h (0,0)
    norm_num [bell, phiMinus] at this
  · have := congrFun h (0,1)
    norm_num [bell, psiPlus] at this
  · have := congrFun h (0,1)
    norm_num [bell, psiMinus] at this

private lemma bell_eigen (c : ℝ) (k : Fin 4) :
    ((1/2 : ℝ) • unnormalizedChoi c) *ᵥ bell k =
      (if k = 0 then (1+3*c)/4 else (1-c)/4 : ℝ) • bell k := by
  funext x
  obtain ⟨i,j⟩ := x
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [bell, phi, phiMinus, psiPlus, psiMinus, mulVec, dotProduct, unnormalizedChoi,
      projector, vecMulVec, Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Complex.real_smul,
      Complex.ofReal_div] <;> ring

private lemma bell_span :
    (∑ k : Fin 4, projector (bell k)) = (2 : ℝ) • (1 : Matrix Ix Ix ℂ) := by
  rw [← bell_resolution]
  simp [bell, Fin.sum_univ_succ, add_assoc]

/-- The phase-averaged qubit map in the frame before the left output rotation. -/
def phaseAverageMap (R : unitary ℍ[ℝ]) : MatrixMap (Fin 2) (Fin 2) ℂ :=
  depol (hopf R⁻¹).imI

/-- Uniform right-phase preparation yields the depolarizing map in the frame before the left
output rotation. Two quarter-turn-separated representatives yield the same mean. The squared
separation of their output Hopf vectors measures the transverse component of the right axis. -/
theorem phase_average_spec (L R q : unitary ℍ[ℝ]) :
    let c := (hopf R⁻¹).imI
    let x := hopf (L * q * R⁻¹)
    let y := hopf (L * (q * unitI) * R⁻¹)
    let u := (spinor (q : ℍ[ℝ])).ofLp
    let v := transportedMean 1 R q
    transportedMean L R q = c • ((L : ℍ[ℝ]) * hopf q * star (L : ℍ[ℝ])) ∧
      (1/2 : ℝ) • (x + y) = transportedMean L R q ∧
      Quaternion.normSq (x-y) = 4 * (1-c^2) ∧
      bloch (phaseAverageMap R (vecMulVec u (star u))) =
        WithLp.toLp 2 ![v.imK, v.imJ, v.imI] ∧
      (∀ A, phaseAverageMap R A =
        c • A + ((1-c)/2) • (A.trace • (1 : Matrix (Fin 2) (Fin 2) ℂ))) ∧
      (∀ A, (phaseAverageMap R A).trace = A.trace) ∧
      ((phaseAverageMap R).IsCompletelyPositive ↔ -1/3 ≤ c) ∧
      (∃ basis : Fin 4 → (Fin 2 × Fin 2 → ℂ),
        (∑ k, vecMulVec (basis k) (star (basis k))) =
          (2 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ∧
        ∀ k, basis k ≠ 0 ∧
          ((1/2 : ℝ) • (phaseAverageMap R).choi_matrix) *ᵥ basis k =
            (if k = 0 then (1+3*c)/4 else (1-c)/4 : ℝ) • basis k) := by
  dsimp
  have hmean := transportedMean_eq L R q
  obtain ⟨hpair, hgap⟩ := hopf_half_phase_mean_and_gap L R q
  refine ⟨hmean, hpair.trans hmean.symm, hgap, ?_, depol_apply _, trace_depol _, ?_, ?_⟩
  · change bloch (phaseAverageMap R (spinDensity q)) = blochCoords (transportedMean 1 R q)
    rw [phaseAverageMap, bloch_depol, bloch_spinDensity, transportedMean_eq, blochCoords_smul]
    simp [adj]
  · simp [phaseAverageMap, depol_cp_iff, axial_component_le_one R]
  · refine ⟨bell, bell_span, fun k => ⟨bell_nonzero k, ?_⟩⟩
    rw [phaseAverageMap, choi_depol]
    exact bell_eigen _ k

end D5.S3.Quantum.AURICOmega.HopfTransport.PhaseAverageChannel
