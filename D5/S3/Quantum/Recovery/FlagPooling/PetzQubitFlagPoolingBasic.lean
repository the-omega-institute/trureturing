/- GID: D5/S3/Quantum/Recovery/FlagPooling/PetzQubitFlagPoolingBasic
   generality: G
   mirror-B: D5/B/S3/Quantum/Recovery/FlagPooling/PetzQubitFlagPoolingBasic
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Actual positive-root qubit flag pooling, Bloch covariance, and defect norms. -/

import D5.S3.Quantum.Measurement.Bloch.QubitBloch
import D5.S3.Quantum.Information.ActualPureQubitGeometry
import D5.S3.Quantum.CommutingMidpoint.Fidelity
import D5.S3.Quantum.Foundation.FiniteTraceDistance
import OmegaBuild.Commands

/-! The positive-root formula and covariance identity for a finite group of qubit flags. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder InnerProductSpace
open D5.S3.Quantum.Measurement.FourQubitParentConstruction (B B_formula_core scalarB)
open D5.S3.Quantum.Information.ActualPureQubitCostInfimum
  (bloch blochMatrix blochMatrix_trace bloch_blochMatrix blochLinear
    bloch_geometry_of_isHermitian norm_bloch_le_trace_of_posSemidef)
open D5.S3.Quantum.CommutingMidpoint (sqrt_trace_square_two sqrt_times_trace_two)
open D5.S3.Quantum.Foundation.FiniteTraceDistance (traceNorm)

namespace D5.S3.Quantum.Recovery.PetzQubitFlagPooling

abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ
abbrev Vec := Fin 3 → ℝ
abbrev Covariance := Matrix (Fin 3) (Fin 3) ℝ

/-- Coordinates of a PSD qubit block, in the Pauli convention of
    ActualPureQubitGeometry and QubitBloch. -/
def weight (S : Qubit) : ℝ := S.trace.re

def vector (S : Qubit) : Vec := WithLp.ofLp (bloch S)

def lengthSq (x : Vec) : ℝ := x ⬝ᵥ x

def radial (S : Qubit) : ℝ := Real.sqrt (weight S ^ 2 - lengthSq (vector S))

def denom (S : Qubit) : ℝ := weight S + radial S

/-- The actual positive-root sandwich. -/
def recovered (S M : Qubit) : Qubit := CFC.sqrt S * M * CFC.sqrt S

private def coordinates : ℝ × Vec →ₗ[ℝ] Qubit where
  toFun p := blochMatrix p.1 (WithLp.toLp 2 p.2)
  map_add' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blochMatrix] <;> ring
  map_smul' c p := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [blochMatrix, Complex.real_smul] <;> ring

namespace Internal

theorem lengthSq_norm (x : Vec) :
    lengthSq x = ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [lengthSq, dotProduct, pow_two]

theorem weight_nonneg {S : Qubit} (hS : S.PosSemidef) : 0 ≤ weight S :=
  (Complex.nonneg_iff.mp hS.trace_nonneg).1

theorem weight_zero {S : Qubit} (hS : S.PosSemidef)
    (h : weight S = 0) : S = 0 := by
  apply hS.trace_eq_zero_iff.mp
  apply Complex.ext
  · simpa [weight] using h
  · simpa using (Complex.nonneg_iff.mp hS.trace_nonneg).2.symm

theorem vector_zero : vector (0 : Qubit) = 0 := by
  funext k
  fin_cases k <;> simp [vector, bloch]

theorem lengthSq_nonneg (v : Vec) : 0 ≤ lengthSq v := by
  simp only [lengthSq, dotProduct, ← sq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

end Internal

open Internal (lengthSq_norm weight_nonneg weight_zero vector_zero lengthSq_nonneg)

private theorem radicand_nonneg {S : Qubit} (hS : S.PosSemidef) :
    0 ≤ weight S ^ 2 - lengthSq (vector S) := by
  have h := norm_bloch_le_trace_of_posSemidef S hS
  rw [lengthSq_norm]
  change 0 ≤ weight S ^ 2 - ‖bloch S‖ ^ 2
  exact sub_nonneg.mpr ((sq_le_sq₀ (norm_nonneg _) (weight_nonneg hS)).mpr h)

private theorem radial_sq {S : Qubit} (hS : S.PosSemidef) :
    radial S ^ 2 = weight S ^ 2 - lengthSq (vector S) :=
  Real.sq_sqrt (radicand_nonneg hS)

private theorem radial_le_weight {S : Qubit} (hS : S.PosSemidef) :
    radial S ≤ weight S := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (weight_nonneg hS)).mp
  change radial S ^ 2 ≤ weight S ^ 2
  rw [radial_sq hS]
  exact sub_le_self _ (lengthSq_nonneg _)

namespace Internal

theorem denom_pos {S : Qubit} (hw : 0 < weight S) : 0 < denom S := by
  unfold denom radial
  positivity

theorem denom_nonneg {S : Qubit} (hS : S.PosSemidef) : 0 ≤ denom S :=
  add_nonneg (weight_nonneg hS) (Real.sqrt_nonneg _)

theorem denom_zero {S : Qubit} (hS : S.PosSemidef)
    (hd : denom S = 0) : S = 0 := by
  apply weight_zero hS
  have hq : 0 ≤ radial S := Real.sqrt_nonneg _
  unfold denom at hd
  linarith [weight_nonneg hS]

end Internal

open Internal (denom_pos denom_nonneg denom_zero)

/-- The quotient is valid also at the zero block, using the field convention 0/0 = 0. -/
theorem lengthSq_div_denom {S : Qubit} (hS : S.PosSemidef) :
    lengthSq (vector S) / denom S = weight S - radial S := by
  by_cases h : denom S = 0
  · rw [denom_zero hS h]
    simp [weight, radial, denom, lengthSq, vector_zero]
  · apply (div_eq_iff h).mpr
    unfold denom
    nlinarith [radial_sq hS]

private theorem det_coordinates (S : Qubit) (hS : S.IsHermitian) :
    S.det.re = (weight S ^ 2 - lengthSq (vector S)) / 4 := by
  have h := (bloch_geometry_of_isHermitian S hS).1
  conv_lhs => rw [h]
  simp [weight, vector, lengthSq, dotProduct, blochMatrix, Matrix.det_fin_two,
    Fin.sum_univ_three, Complex.mul_re, Complex.mul_im]
  ring

private theorem radial_eq_det {S : Qubit} (hS : S.PosSemidef) :
    radial S = 2 * Real.sqrt S.det.re := by
  apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity : 0 ≤ 2 * Real.sqrt S.det.re)).mp
  change radial S ^ 2 = (2 * Real.sqrt S.det.re) ^ 2
  rw [radial_sq hS, mul_pow, Real.sq_sqrt ((Complex.nonneg_iff.mp hS.det_nonneg).1),
    det_coordinates S hS.isHermitian]
  ring

/-- The positive square root itself, with no inverse of the block. The positive
    trace condition allows singular nonzero blocks. -/
theorem actual_root {S : Qubit} (hS : S.PosSemidef) (hw : 0 < weight S) :
    CFC.sqrt S =
      blochMatrix (Real.sqrt (denom S))
        (WithLp.toLp 2 ((Real.sqrt (denom S))⁻¹ • vector S)) := by
  let a := Real.sqrt (denom S)
  have ha : 0 < a := Real.sqrt_pos.2 (denom_pos hw)
  have ha2 : a ^ 2 = denom S := Real.sq_sqrt (denom_nonneg hS)
  have ht : (CFC.sqrt S).trace.re = a := by
    have hs := sqrt_trace_square_two S hS
    rw [← radial_eq_det hS] at hs
    have hnonneg := (Complex.nonneg_iff.mp (CFC.sqrt_nonneg S).posSemidef.trace_nonneg).1
    change (CFC.sqrt S).trace.re ^ 2 = denom S at hs
    exact (sq_eq_sq₀ hnonneg ha.le).mp (hs.trans ha2.symm)
  have hv : a • vector (CFC.sqrt S) = vector S := by
    have he := sqrt_times_trace_two S hS
    rw [ht] at he
    funext k
    have h := congrArg (fun A : Qubit => vector A k) he
    fin_cases k <;>
      simp [vector, bloch, Complex.mul_re, Complex.mul_im] at h ⊢ <;>
      linarith
  have hv' : vector (CFC.sqrt S) = a⁻¹ • vector S := by
    rw [← hv, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  have hr := (bloch_geometry_of_isHermitian (CFC.sqrt S)
    (CFC.sqrt_nonneg S).posSemidef.isHermitian).1
  calc
    CFC.sqrt S = blochMatrix (CFC.sqrt S).trace.re
        (WithLp.toLp 2 (vector (CFC.sqrt S))) := by
      simpa [vector] using hr
    _ = _ := by rw [ht, hv']

/-- Pauli sandwich multiplication in the complex matrix algebra. -/
private theorem pauli_sandwich (a : ℝ) (b m : Vec) :
    blochMatrix a (WithLp.toLp 2 b) * B (WithLp.toLp 2 m) *
        blochMatrix a (WithLp.toLp 2 b) =
      blochMatrix (a * (b ⬝ᵥ m))
        (WithLp.toLp 2 (((a ^ 2 - lengthSq b) / 2) • m + (b ⬝ᵥ m) • b)) := by
  rw [B_formula_core]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [blochMatrix, lengthSq, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_three, pow_two, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im] <;> ring

/-- The exact single-block vector term. The trace-one assumption is unnecessary. -/
theorem recovered_pauli {S : Qubit} (hS : S.PosSemidef) (m : Vec) :
    recovered S (B (WithLp.toLp 2 m)) =
      blochMatrix (vector S ⬝ᵥ m)
        (WithLp.toLp 2
          (radial S • m + ((vector S ⬝ᵥ m) / denom S) • vector S)) := by
  by_cases hw : weight S = 0
  · rw [weight_zero hS hw]
    simp [recovered, vector_zero, weight, radial, denom, lengthSq, blochMatrix] <;>
      ext i j <;> fin_cases i <;> fin_cases j <;> simp
  · have hp := lt_of_le_of_ne (weight_nonneg hS) (Ne.symm hw)
    let a := Real.sqrt (denom S)
    have ha : a ≠ 0 := (Real.sqrt_pos.2 (denom_pos hp)).ne'
    have ha2 : a ^ 2 = denom S := Real.sq_sqrt (denom_nonneg hS)
    unfold recovered
    rw [actual_root hS hp, pauli_sandwich]
    change blochMatrix (a * ((a⁻¹ • vector S) ⬝ᵥ m))
      (WithLp.toLp 2 (((a ^ 2 - lengthSq (a⁻¹ • vector S)) / 2) • m +
        ((a⁻¹ • vector S) ⬝ᵥ m) • (a⁻¹ • vector S))) = _
    have hdot : ((a⁻¹ • vector S) ⬝ᵥ m) = a⁻¹ * (vector S ⬝ᵥ m) := by
      simp [smul_dotProduct]
    have hlen : lengthSq (a⁻¹ • vector S) = lengthSq (vector S) / denom S := by
      rw [lengthSq, smul_dotProduct, dotProduct_smul]
      change a⁻¹ * (a⁻¹ * lengthSq (vector S)) = _
      rw [← ha2]
      field_simp [ha] <;> ring
    have hcoeff : (a ^ 2 - lengthSq (a⁻¹ • vector S)) / 2 = radial S := by
      rw [ha2, hlen, lengthSq_div_denom hS, denom]
      ring
    have htrace : a * ((a⁻¹ • vector S) ⬝ᵥ m) = vector S ⬝ᵥ m := by
      rw [hdot]
      field_simp [ha]
    have hscale : (a⁻¹ * (vector S ⬝ᵥ m)) * a⁻¹ =
        (vector S ⬝ᵥ m) / denom S := by
      rw [← ha2]
      field_simp [ha]
      <;> ring
    rw [htrace, hcoeff, hdot, smul_smul, hscale]

theorem recovered_scalarB {S : Qubit} (hS : S.PosSemidef) (m0 : ℝ) (m : Vec) :
    recovered S (scalarB m0 (WithLp.toLp 2 m)) =
      (m0 : ℂ) • S + blochMatrix (vector S ⬝ᵥ m)
        (WithLp.toLp 2
          (radial S • m + ((vector S ⬝ᵥ m) / denom S) • vector S)) := by
  unfold recovered scalarB
  rw [mul_add, add_mul, Matrix.mul_smul, mul_one, Matrix.smul_mul,
    CFC.sqrt_mul_sqrt_self S hS.nonneg]
  rw [← recovered, recovered_pauli hS]

section FiniteGroup

variable {ι : Type*} [Fintype ι]

/-- A single pooled group, indexed by an arbitrary finite type. -/
def pooled (S : ι → Qubit) : Qubit := ∑ j, S j

def totalDenom (S : ι → Qubit) : ℝ := ∑ j, denom (S j)

def covariance (S : ι → Qubit) : Covariance :=
  (∑ j, (denom (S j))⁻¹ • vecMulVec (vector (S j)) (vector (S j))) -
    (denom (pooled S))⁻¹ • vecMulVec (vector (pooled S)) (vector (pooled S))

def complement (C : Covariance) : Covariance := C.trace • 1 - C

def transverse (S : ι → Qubit) : Covariance := complement (covariance S)

def defect (S : ι → Qubit) (M : Qubit) : Qubit :=
  recovered (pooled S) M - ∑ j, recovered (S j) M

namespace Internal

theorem pooled_psd (S : ι → Qubit) (hS : ∀ j, (S j).PosSemidef) :
    (pooled S).PosSemidef :=
  Matrix.posSemidef_sum Finset.univ (fun j _ => hS j)

theorem pooled_weight (S : ι → Qubit) :
    weight (pooled S) = ∑ j, weight (S j) := by
  simp [weight, pooled, Matrix.trace_sum, Complex.re_sum]

theorem pooled_vector (S : ι → Qubit) :
    vector (pooled S) = ∑ j, vector (S j) := by
  change (blochLinear (∑ j, S j)).ofLp = ∑ j, (blochLinear (S j)).ofLp
  rw [map_sum, WithLp.ofLp_sum]

end Internal

open Internal (pooled_psd pooled_weight pooled_vector)

/-- Exact trace of the covariance loss. -/
theorem covariance_trace (S : ι → Qubit) (hS : ∀ j, (S j).PosSemidef) :
    (covariance S).trace = denom (pooled S) - totalDenom S := by
  have h (A : Qubit) (hA : A.PosSemidef) :
      ((denom A)⁻¹ • vecMulVec (vector A) (vector A)).trace =
        weight A - radial A := by
    rw [Matrix.trace_smul, Matrix.trace_vecMulVec]
    change (denom A)⁻¹ * lengthSq (vector A) = _
    rw [mul_comm, ← div_eq_mul_inv, lengthSq_div_denom hA]
  simp only [covariance, Matrix.trace_sub, Matrix.trace_sum, h _ (pooled_psd S hS)]
  rw [Finset.sum_congr rfl (fun j _ => h (S j) (hS j)), Finset.sum_sub_distrib]
  simp only [denom, totalDenom]
  rw [Finset.sum_add_distrib, pooled_weight]
  ring

private theorem covariance_action (S : ι → Qubit) (m : Vec) :
    covariance S *ᵥ m =
      (∑ j, ((vector (S j) ⬝ᵥ m) / denom (S j)) • vector (S j)) -
      ((vector (pooled S) ⬝ᵥ m) / denom (pooled S)) • vector (pooled S) := by
  rw [covariance, Matrix.sub_mulVec, Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
  simp only [inv_mul_eq_div]

/-- Actual-root pooling identity for the full Hermitian likelihood.
    No invertibility or positive-weight assumption is needed for any block. -/
theorem actual_pooling_scalarB (S : ι → Qubit) (hS : ∀ j, (S j).PosSemidef)
    (m0 : ℝ) (m : Vec) :
    defect S (scalarB m0 (WithLp.toLp 2 m)) =
      blochMatrix 0 (WithLp.toLp 2 (transverse S *ᵥ m)) := by
  classical
  let z (A : Qubit) : Vec :=
    radial A • m + ((vector A ⬝ᵥ m) / denom A) • vector A
  let p (A : Qubit) : ℝ × Vec := (vector A ⬝ᵥ m, z A)
  have h (A : Qubit) (hA : A.PosSemidef) :
      recovered A (scalarB m0 (WithLp.toLp 2 m)) =
        (m0 : ℂ) • A + coordinates (p A) := recovered_scalarB hA m0 m
  unfold defect
  rw [h _ (pooled_psd S hS)]
  simp_rw [h _ (hS _)]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← map_sum]
  change (m0 : ℂ) • pooled S + coordinates (p (pooled S)) -
    ((m0 : ℂ) • pooled S + coordinates (∑ j, p (S j))) = _
  rw [add_sub_add_left_eq_sub, ← map_sub]
  have hp : p (pooled S) - ∑ j, p (S j) = (0, transverse S *ᵥ m) := by
    apply Prod.ext
    · simp only [Prod.fst_sub, Prod.fst_sum, p]
      rw [pooled_vector, sum_dotProduct, sub_self]
    · simp only [Prod.snd_sub, Prod.snd_sum, p]
      rw [transverse, complement, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, covariance_trace S hS, covariance_action]
      have hrad : denom (pooled S) - totalDenom S =
          radial (pooled S) - ∑ j, radial (S j) := by
        simp only [denom, totalDenom]
        rw [Finset.sum_add_distrib, pooled_weight]
        ring
      rw [hrad, sub_smul]
      simp only [z, Finset.sum_add_distrib, ← Finset.sum_smul]
      abel
  rw [hp] <;> rfl

/-- Coordinate-free input interface to the same actual defect. -/
theorem actual_pooling (S : ι → Qubit) (hS : ∀ j, (S j).PosSemidef)
    (M : Qubit) (hM : M.IsHermitian) :
    defect S M = blochMatrix 0
      (WithLp.toLp 2 (transverse S *ᵥ ((1 / 2 : ℝ) • vector M))) := by
  have hrepr : M = scalarB (weight M / 2)
      (WithLp.toLp 2 ((1 / 2 : ℝ) • vector M)) := by
    conv_lhs => rw [(bloch_geometry_of_isHermitian M hM).1]
    rw [scalarB, B_formula_core]
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [weight, vector, blochMatrix] <;> ring
  conv_lhs => rw [hrepr]
  exact actual_pooling_scalarB S hS _ _

end FiniteGroup

section WeightedMoments

variable {ι : Type*} [Fintype ι]

/-- Centered weighted covariance for arbitrary scalar coordinates. Zero weights
    contribute zero, provided the corresponding unnormalized coordinates vanish. -/
private theorem centered_pair (w x y : ι → ℝ)
    (hW : (∑ j, w j) ≠ 0)
    (hx : ∀ j, w j = 0 → x j = 0)
    (hy : ∀ j, w j = 0 → y j = 0) :
    (∑ j, w j * (x j / w j - (∑ k, x k) / (∑ k, w k)) *
        (y j / w j - (∑ k, y k) / (∑ k, w k))) =
      (∑ j, x j * y j / w j) -
        (∑ j, x j) * (∑ j, y j) / (∑ j, w j) := by
  let W := ∑ j, w j
  let X := ∑ j, x j
  let Y := ∑ j, y j
  change (∑ j, w j * (x j / w j - X / W) * (y j / w j - Y / W)) =
    (∑ j, x j * y j / w j) - X * Y / W
  calc
    _ = ∑ j, (x j * y j / w j - x j * (Y / W) -
        (X / W) * y j + w j * ((X / W) * (Y / W))) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : w j = 0
      · simp [hj, hx j hj, hy j hj]
      · field_simp [hj, show W ≠ 0 from hW]
        <;> ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum]
      change (∑ j, x j * y j / w j) - X * (Y / W) -
        (X / W) * Y + W * (X / W * (Y / W)) = _
      field_simp [show W ≠ 0 from hW]
      <;> ring

private theorem centered_length (w : ι → ℝ) (x : ι → Vec)
    (hW : (∑ j, w j) ≠ 0) (hx : ∀ j, w j = 0 → x j = 0) :
    (∑ j, w j * lengthSq ((w j)⁻¹ • x j -
        (∑ k, w k)⁻¹ • ∑ k, x k)) =
      (∑ j, lengthSq (x j) / w j) -
        lengthSq (∑ j, x j) / (∑ j, w j) := by
  have h (i : Fin 3) := centered_pair w (fun j => x j i) (fun j => x j i) hW
    (fun j hj => by simp [hx j hj]) (fun j hj => by simp [hx j hj])
  have hleft : (∑ j, w j * lengthSq ((w j)⁻¹ • x j -
        (∑ k, w k)⁻¹ • ∑ k, x k)) =
      ∑ i : Fin 3, ∑ j, w j * (x j i / w j - (∑ k, x k i) / (∑ k, w k)) *
        (x j i / w j - (∑ k, x k i) / (∑ k, w k)) := by
    simp only [lengthSq, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply, ← div_eq_inv_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    simp only [Finset.sum_div]
  rw [hleft]
  simp_rw [h]
  rw [Finset.sum_sub_distrib]
  simp only [lengthSq, dotProduct, Finset.sum_apply, Finset.sum_div]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))) (t := (Finset.univ : Finset ι))]

end WeightedMoments

section Positivity

variable {ι : Type*} [Fintype ι]

open Internal (pooled_psd pooled_weight pooled_vector)

namespace Internal

theorem pooled_zero {S : ι → Qubit} (hS : ∀ j, (S j).PosSemidef)
    (hw : weight (pooled S) = 0) : ∀ j, S j = 0 := by
  rw [pooled_weight] at hw
  have h := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => weight_nonneg (hS j))).1 hw
  exact fun j => weight_zero (hS j) (h j (Finset.mem_univ _))

theorem totalDenom_pos {S : ι → Qubit} (_hS : ∀ j, (S j).PosSemidef)
    (hw : 0 < weight (pooled S)) : 0 < totalDenom S := by
  have h : weight (pooled S) ≤ totalDenom S := by
    rw [pooled_weight, totalDenom]
    exact Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (Real.sqrt_nonneg _)
  exact hw.trans_le h

end Internal

open Internal (pooled_zero totalDenom_pos)

/-- A zero-total-weight group has identically zero recovery defect. -/
theorem zero_weight_defect (S : ι → Qubit) (hS : ∀ j, (S j).PosSemidef)
    (hw : weight (pooled S) = 0) (M : Qubit) : defect S M = 0 := by
  have hz := pooled_zero hS hw
  have hp := weight_zero (pooled_psd S hS) hw
  simp [defect, recovered, hp, hz, CFC.sqrt_zero]

/-- Weighted variance in the normalized Bloch vectors, ignoring zero blocks. -/
def blochVariance (S : ι → Qubit) : ℝ :=
  ∑ j, weight (S j) * lengthSq ((weight (S j))⁻¹ • vector (S j) -
    (weight (pooled S))⁻¹ • vector (pooled S))

/-- The radial (upper hemisphere) coordinate has a corresponding variance. -/
private def radialVariance (S : ι → Qubit) : ℝ :=
  ∑ j, weight (S j) * (radial (S j) / weight (S j) -
    (∑ k, radial (S k)) / weight (pooled S)) ^ 2

namespace Internal

theorem blochVariance_nonneg (S : ι → Qubit)
    (hS : ∀ j, (S j).PosSemidef) : 0 ≤ blochVariance S :=
  Finset.sum_nonneg fun j _ =>
    mul_nonneg (weight_nonneg (hS j)) (lengthSq_nonneg _)

end Internal

open Internal (blochVariance_nonneg)

private theorem radialVariance_nonneg (S : ι → Qubit)
    (hS : ∀ j, (S j).PosSemidef) : 0 ≤ radialVariance S :=
  Finset.sum_nonneg fun j _ => mul_nonneg (weight_nonneg (hS j)) (sq_nonneg _)

/-- Variance of the lifted upper-hemisphere vectors. This algebraic identity
    works at the boundary of the Bloch ball. -/
private theorem hemisphere_variance (S : ι → Qubit)
    (hS : ∀ j, (S j).PosSemidef) (hw : 0 < weight (pooled S)) :
    blochVariance S + radialVariance S =
      (radial (pooled S) ^ 2 - (∑ j, radial (S j)) ^ 2) /
        weight (pooled S) := by
  have hW : (∑ j, weight (S j)) ≠ 0 := by rw [← pooled_weight]; exact hw.ne'
  have hz (j : ι) (hj : weight (S j) = 0) : vector (S j) = 0 := by
    rw [weight_zero (hS j) hj, vector_zero]
  have hqz (j : ι) (hj : weight (S j) = 0) : radial (S j) = 0 := by
    rw [weight_zero (hS j) hj]
    simp [radial, weight, vector_zero, lengthSq]
  have hv := centered_length (fun j => weight (S j)) (fun j => vector (S j)) hW hz
  rw [← pooled_weight, ← pooled_vector] at hv
  change blochVariance S = _ at hv
  have hq := centered_pair (fun j => weight (S j)) (fun j => radial (S j))
    (fun j => radial (S j)) hW hqz hqz
  rw [← pooled_weight] at hq
  simp only [mul_assoc, ← pow_two] at hq
  change radialVariance S = _ at hq
  have hsum : (∑ j, lengthSq (vector (S j)) / weight (S j)) +
      (∑ j, radial (S j) ^ 2 / weight (S j)) = weight (pooled S) := by
    rw [← Finset.sum_add_distrib, pooled_weight]
    apply Finset.sum_congr rfl
    intro j _
    rw [← add_div, radial_sq (hS j)]
    by_cases hj : weight (S j) = 0
    · simp [hj]
    · apply (div_eq_iff hj).mpr
      ring
  rw [hv, hq]
  have hs := radial_sq (pooled_psd S hS)
  rw [hs]
  have hs' := congrArg (fun r : ℝ => r * weight (pooled S)) hsum
  field_simp [hw.ne']
  <;> nlinarith only [hs']

/-- Quantitative concavity, including singular and zero blocks. -/
theorem denom_gap_ge_variance (S : ι → Qubit)
    (hS : ∀ j, (S j).PosSemidef) :
    blochVariance S / 2 ≤ denom (pooled S) - totalDenom S := by
  by_cases hw : weight (pooled S) = 0
  · have hz := pooled_zero hS hw
    have hp := weight_zero (pooled_psd S hS) hw
    simp [blochVariance, totalDenom, denom, radial, weight, vector_zero, lengthSq, hz, hp]
  · have hp := lt_of_le_of_ne (weight_nonneg (pooled_psd S hS)) (Ne.symm hw)
    let W := weight (pooled S)
    let q := radial (pooled S)
    let Q := ∑ j, radial (S j)
    have hvar := hemisphere_variance S hS hp
    have hnon := blochVariance_nonneg S hS
    have hnon' := radialVariance_nonneg S hS
    have hs : (blochVariance S + radialVariance S) * W = q ^ 2 - Q ^ 2 :=
      (eq_div_iff hp.ne').mp hvar
    have hsq : Q ^ 2 ≤ q ^ 2 := by
      have h := mul_nonneg (add_nonneg hnon hnon') hp.le
      change 0 ≤ (blochVariance S + radialVariance S) * W at h
      linarith
    have hQ : 0 ≤ Q := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
    have hq : 0 ≤ q := Real.sqrt_nonneg _
    have hgap : Q ≤ q := (sq_le_sq₀ hQ hq).mp hsq
    have hqW : q ≤ W := radial_le_weight (pooled_psd S hS)
    have hQW : Q ≤ W := hgap.trans hqW
    have hupper : (q - Q) * (q + Q) ≤ (q - Q) * (2 * W) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hgap)
    have hlower : blochVariance S * W ≤
        (blochVariance S + radialVariance S) * W :=
      mul_le_mul_of_nonneg_right (by linarith) hp.le
    have hbound : blochVariance S ≤ 2 * (q - Q) := by
      apply le_of_mul_le_mul_right _ hp
      nlinarith only [hs, hupper, hlower]
    have h : denom (pooled S) - totalDenom S = q - Q := by
      simp only [denom, totalDenom]
      rw [Finset.sum_add_distrib, pooled_weight]
      dsimp [q, Q]
      ring
    rw [h]
    linarith

theorem totalDenom_le (S : ι → Qubit) (hS : ∀ j, (S j).PosSemidef) :
    totalDenom S ≤ denom (pooled S) :=
  sub_nonneg.mp ((div_nonneg (blochVariance_nonneg S hS) (by norm_num : 0 ≤ (2 : ℝ))).trans
    (denom_gap_ge_variance S hS))

/-- Matrix-valued weighted covariance decomposition, using the exact pooled
    denominator and the sum of the individual denominators. -/
theorem covariance_decomposition (S : ι → Qubit)
    (hS : ∀ j, (S j).PosSemidef) (hw : 0 < weight (pooled S)) :
    covariance S =
      (∑ j, denom (S j) • vecMulVec
        ((denom (S j))⁻¹ • vector (S j) - (totalDenom S)⁻¹ • vector (pooled S))
        ((denom (S j))⁻¹ • vector (S j) - (totalDenom S)⁻¹ • vector (pooled S))) +
      ((denom (pooled S) - totalDenom S) /
        (totalDenom S * denom (pooled S))) •
        vecMulVec (vector (pooled S)) (vector (pooled S)) := by
  have hD := totalDenom_pos hS hw
  have hd := denom_pos hw
  ext a b
  have h (i : Fin 3) (j : ι) (hj : denom (S j) = 0) : vector (S j) i = 0 := by
    rw [denom_zero (hS j) hj, vector_zero]
    rfl
  have hpair := centered_pair (fun j => denom (S j)) (fun j => vector (S j) a)
    (fun j => vector (S j) b) hD.ne' (h a) (h b)
  have ha : (∑ j, vector (S j) a) = vector (pooled S) a := by
    rw [pooled_vector, Finset.sum_apply]
  have hb : (∑ j, vector (S j) b) = vector (pooled S) b := by
    rw [pooled_vector, Finset.sum_apply]
  rw [ha, hb] at hpair
  change (∑ j, denom (S j) *
    (vector (S j) a / denom (S j) - vector (pooled S) a / totalDenom S) *
    (vector (S j) b / denom (S j) - vector (pooled S) b / totalDenom S)) = _ at hpair
  simp only [covariance, Matrix.sub_apply, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  change (∑ j, _) = (∑ j, _) -
    vector (pooled S) a * vector (pooled S) b / totalDenom S at hpair
  simp only [div_eq_inv_mul, mul_assoc] at hpair
  rw [hpair]
  field_simp [hD.ne', hd.ne']
  <;> ring

/-- The covariance is genuinely PSD as a real three-by-three matrix. -/
theorem covariance_psd (S : ι → Qubit) (hS : ∀ j, (S j).PosSemidef) :
    (covariance S).PosSemidef := by
  by_cases hw : weight (pooled S) = 0
  · have hp := weight_zero (pooled_psd S hS) hw
    have hz := pooled_zero hS hw
    simpa [covariance, hz, hp, vector_zero] using (Matrix.PosSemidef.zero : (0 : Covariance).PosSemidef)
  · have hp := lt_of_le_of_ne (weight_nonneg (pooled_psd S hS)) (Ne.symm hw)
    rw [covariance_decomposition S hS hp]
    have houter (v : Vec) : (vecMulVec v v).PosSemidef := by
      simpa using Matrix.posSemidef_vecMulVec_self_star v
    exact (Matrix.posSemidef_sum Finset.univ fun j _ =>
      (houter _).smul (denom_nonneg (hS j))).add
      ((houter _).smul (div_nonneg (sub_nonneg.mpr (totalDenom_le S hS))
        (mul_nonneg (totalDenom_pos hS hp).le (denom_pos hp).le)))

/-- Every eigenvalue of a PSD real matrix lies below its trace. We use the
    actual orthonormal spectral decomposition to obtain the PSD complement. -/
private theorem complement_psd (C : Covariance) (hC : C.PosSemidef) :
    (complement C).PosSemidef := by
  let U := hC.isHermitian.eigenvectorUnitary
  let eigen := hC.isHermitian.eigenvalues
  have htrace : C.trace = ∑ j, eigen j := by
    simpa [eigen] using hC.isHermitian.trace_eq_sum_eigenvalues
  have hEigen (i : Fin 3) : 0 ≤ C.trace - eigen i := by
    rw [htrace]
    exact sub_nonneg.mpr (Finset.single_le_sum
      (fun j _ => hC.eigenvalues_nonneg j) (Finset.mem_univ i))
  have hD : (diagonal (fun i => C.trace - eigen i)).PosSemidef :=
    posSemidef_diagonal_iff.mpr hEigen
  have he : complement C =
      (U : Covariance) * diagonal (fun i => C.trace - eigen i) * (U : Covariance)ᴴ := by
    unfold complement
    rw [show diagonal (fun i => C.trace - eigen i) =
      C.trace • (1 : Covariance) - diagonal eigen by
        ext i j
        by_cases hij : i = j <;> simp [hij]]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one]
    have hU : (U : Covariance) * (U : Covariance)ᴴ = 1 := by
      rw [← Matrix.star_eq_conjTranspose]
      exact Unitary.mul_star_self_of_mem U.property
    rw [hU]
    congr 1
    exact hC.isHermitian.spectral_theorem
  rw [he]
  exact hD.mul_mul_conjTranspose_same (U : Covariance)

theorem transverse_psd (S : ι → Qubit) (hS : ∀ j, (S j).PosSemidef) :
    (transverse S).PosSemidef :=
  complement_psd _ (covariance_psd S hS)

end Positivity

/-- A traceless Bloch matrix has the scalar Gram matrix determined by its
    Euclidean vector length. -/
theorem traceless_traceNorm (x : Vec) :
    traceNorm (blochMatrix 0 (WithLp.toLp 2 x)) = ‖WithLp.toLp 2 x‖ := by
  let A := blochMatrix 0 (WithLp.toLp 2 x)
  let r := ‖WithLp.toLp 2 x‖ / 2
  have hr : r ^ 2 = lengthSq x / 4 := by
    rw [lengthSq_norm]
    dsimp [r]
    ring
  let R : Qubit := diagonal (fun _ : Fin 2 => (r : ℂ))
  have hR : R.PosSemidef := by
    apply posSemidef_diagonal_iff.mpr
    intro i
    exact_mod_cast (show 0 ≤ r from by dsimp [r]; positivity)
  have hA : A.IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [A, blochMatrix]
  have hs : R * R = Aᴴ * A := by
    rw [hA.eq]
    ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [A, R, blochMatrix, Matrix.mul_apply,
        Fin.sum_univ_two, Complex.mul_re, Complex.mul_im] <;>
      nlinarith [show r ^ 2 = (x 0 * x 0 + x 1 * x 1 + x 2 * x 2) / 4 by
        simpa [lengthSq, dotProduct, Fin.sum_univ_three] using hr]
  change traceNorm A = _
  unfold traceNorm
  rw [CFC.sqrt_unique hs hR.nonneg]
  simp [R, Matrix.trace_diagonal, Fin.sum_univ_two, r]
  <;> ring

private theorem pairing_traceless (m0 : ℝ) (m x : Vec) :
    Matrix.trace (scalarB m0 (WithLp.toLp 2 m) *
      blochMatrix 0 (WithLp.toLp 2 x)) = ((m ⬝ᵥ x : ℝ) : ℂ) := by
  apply Complex.ext <;>
    simp [scalarB, B_formula_core, blochMatrix, Matrix.trace_fin_two,
      Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, dotProduct,
      Fin.sum_univ_three, Complex.mul_re, Complex.mul_im] <;> ring

section DefectNorm

variable {ι : Type*} [Fintype ι]

theorem actual_pooling_traceNorm (S : ι → Qubit) (hS : ∀ j, (S j).PosSemidef)
    (m0 : ℝ) (m : Vec) :
    traceNorm (defect S (scalarB m0 (WithLp.toLp 2 m))) =
      ‖WithLp.toLp 2 (transverse S *ᵥ m)‖ := by
  rw [actual_pooling_scalarB S hS, traceless_traceNorm]

theorem actual_pooling_pairing (S : ι → Qubit) (hS : ∀ j, (S j).PosSemidef)
    (m0 : ℝ) (m : Vec) :
    Matrix.trace (scalarB m0 (WithLp.toLp 2 m) *
      defect S (scalarB m0 (WithLp.toLp 2 m))) =
        ((m ⬝ᵥ (transverse S *ᵥ m) : ℝ) : ℂ) := by
  rw [actual_pooling_scalarB S hS, pairing_traceless]

/-- A scalar likelihood is pooled exactly. -/
theorem actual_pooling_scalar (S : ι → Qubit) (hS : ∀ j, (S j).PosSemidef)
    (m0 : ℝ) : defect S ((m0 : ℂ) • (1 : Qubit)) = 0 := by
  have hM : scalarB m0 (WithLp.toLp 2 (0 : Vec)) = (m0 : ℂ) • (1 : Qubit) := by
    rw [scalarB, B_formula_core]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [← hM, actual_pooling_scalarB S hS]
  simp [blochMatrix] <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

end DefectNorm

end D5.S3.Quantum.Recovery.PetzQubitFlagPooling
