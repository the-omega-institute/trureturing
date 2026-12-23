/- GID: D5/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/QuaternionWalk
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/CayleyMultipleStateTransfer/QuaternionWalk
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The quaternion skew walk at π/(6√3) is the row permutation for the central involution. -/

import D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.QuaternionGroupRing
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Module

/-! Transfer on the quaternion quotient by exponentiation of the signed adjacency. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false


open NormedSpace

section Rotation

variable {R : Type*} [Ring R] [Algebra ℝ R]

private def rotationAlgebra
    (Pplus Pminus B : R)
    (hone : Pplus + Pminus = 1)
    (hpp : Pplus * Pplus = Pplus) (hmm : Pminus * Pminus = Pminus)
    (hpm : Pplus * Pminus = 0) (hmp : Pminus * Pplus = 0)
    (hpb : Pplus * B = 0) (hbp : B * Pplus = 0)
    (hmb : Pminus * B = B) (hbm : B * Pminus = B)
    (hbb : B * B = -Pminus) : ℝ × ℂ →ₐ[ℝ] R where
  toFun v := v.1 • Pplus + v.2.re • Pminus + v.2.im • B
  map_zero' := by simp
  map_one' := by simpa using hone
  map_add' v w := by
    simp only [Prod.fst_add, Prod.snd_add, Complex.add_re, Complex.add_im, add_smul]
    abel
  map_mul' v w := by
    simp only [Prod.fst_mul, Prod.snd_mul, Complex.mul_re, Complex.mul_im,
      add_mul, mul_add, smul_mul_smul_comm, hpp, hmm, hpm, hmp, hpb, hbp, hmb, hbm, hbb,
      smul_zero, add_zero, zero_add]
    module
  commutes' t := by
    change t • Pplus + t • Pminus + (0 : ℝ) • B = algebraMap ℝ R t
    rw [zero_smul, add_zero, ← smul_add, hone, Algebra.smul_def, mul_one]

end Rotation

section Exponential

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [Algebra ℚ R]

private theorem exp_pi_smul_of_involution (Z B : R)
    (hzz : Z * Z = 1) (hbz : B * Z = -B) (hzb : Z * B = -B)
    (hbb : B * B = (2 : ℝ)⁻¹ • (Z - 1)) :
    exp (Real.pi • B) = Z := by
  let Pplus : R := (2 : ℝ)⁻¹ • (1 + Z)
  let Pminus : R := (2 : ℝ)⁻¹ • (1 - Z)
  have hone : Pplus + Pminus = 1 := by
    dsimp [Pplus, Pminus]
    module
  have hdiff : Pplus - Pminus = Z := by
    dsimp [Pplus, Pminus]
    module
  have hpb : Pplus * B = 0 := by
    simp [Pplus, add_mul, hzb]
  have hbp : B * Pplus = 0 := by
    simp [Pplus, mul_add, hbz]
  have hmb : Pminus * B = B := by
    have h := congrArg (fun P => P * B) hone
    simpa only [add_mul, hpb, zero_add, one_mul] using h
  have hbm : B * Pminus = B := by
    have h := congrArg (fun P => B * P) hone
    simpa only [mul_add, hbp, zero_add, mul_one] using h
  have hbb' : B * B = -Pminus := by
    rw [hbb]
    dsimp [Pminus]
    module
  have hprod : Pplus * Pminus = 0 := by
    simp [Pplus, Pminus, add_mul, mul_sub, hzz]
    abel
  have hprod' : Pminus * Pplus = 0 := by
    simp [Pplus, Pminus, sub_mul, mul_add, hzz]
    module
  have hpp : Pplus * Pplus = Pplus := by
    have h := congrArg (fun P => Pplus * P) hone
    simpa only [mul_add, hprod, add_zero, mul_one] using h
  have hmm : Pminus * Pminus = Pminus := by
    have h := congrArg (fun P => Pminus * P) hone
    simpa only [mul_add, hprod', zero_add, mul_one] using h
  let F := rotationAlgebra Pplus Pminus B hone hpp hmm hprod hprod' hpb hbp hmb hbm hbb'
  have hF : Continuous F := by
    change Continuous (fun v : ℝ × ℂ => v.1 • Pplus + v.2.re • Pminus + v.2.im • B)
    fun_prop
  have hphase : exp ((Real.pi : ℂ) * Complex.I) = (-1 : ℂ) := by
    rw [← Complex.exp_eq_exp_ℂ, Complex.exp_pi_mul_I]
  have hin : F (0, (Real.pi : ℂ) * Complex.I) = Real.pi • B := by
    change (0 : ℝ) • Pplus + (((Real.pi : ℂ) * Complex.I).re) • Pminus +
      (((Real.pi : ℂ) * Complex.I).im) • B = _
    simp [Complex.mul_re, Complex.mul_im]
  have hout : F (exp ((0 : ℝ), (Real.pi : ℂ) * Complex.I)) = Z := by
    change ((exp ((0 : ℝ), (Real.pi : ℂ) * Complex.I)).1) • Pplus +
      ((exp ((0 : ℝ), (Real.pi : ℂ) * Complex.I)).2.re) • Pminus +
      ((exp ((0 : ℝ), (Real.pi : ℂ) * Complex.I)).2.im) • B = Z
    simpa [hphase, sub_eq_add_neg] using hdiff
  exact (congrArg exp hin).symm.trans ((map_exp F.toRingHom hF _).symm.trans hout)

end Exponential

open scoped MonoidAlgebra
open NormedSpace

namespace D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.Quaternion

noncomputable section

local instance : DecidableEq Q := Classical.decEq Q
local instance : Fintype Q := Fintype.ofFinite Q

abbrev RealMatrix := Matrix Q Q ℝ

/-- The row permutation, with its nonzero entry in column `x * h` of row `x`. -/
def rowRegular (h : Q) : RealMatrix := fun x y => if y = x * h then 1 else 0

private def rowRepresentation : Q →* RealMatrix where
  toFun := rowRegular
  map_one' := by
    ext x y
    rw [Matrix.one_apply]
    simp [rowRegular, eq_comm]
  map_mul' h k := by
    ext x y
    rw [Matrix.mul_apply]
    change (if y = x * (h * k) then (1 : ℝ) else 0) =
      ∑ u : Q, (if u = x * h then (1 : ℝ) else 0) * (if y = u * k then 1 else 0)
    rw [Finset.sum_eq_single (x * h)]
    · simp [mul_assoc]
    · intro u _ hu
      simp [hu]
    · simp

private def rowGroupRing : ℤ[Q] →ₐ[ℤ] RealMatrix :=
  MonoidAlgebra.lift ℤ RealMatrix Q rowRepresentation

private theorem rowGroupRing_basis (h : Q) : rowGroupRing (basisQ h) = rowRegular h :=
  MonoidAlgebra.lift_of _ _

def quaternionAdjacency : RealMatrix :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3,
    (rowRegular (pos i j k) - rowRegular (pos i j k)⁻¹)

private theorem rowGroupRing_skew : rowGroupRing skew = quaternionAdjacency := by
  simp only [skew, quaternionAdjacency, map_sum, map_sub, rowGroupRing_basis]

private theorem skew_annihilates : skew * (1 + basisQ z) = 0 := by
  have he : Commute e positiveProduct :=
    ((commute_e coord₁).mul_right (commute_e coord₂)).mul_right (commute_e coord₃)
  have hz : basisQ z * basisQ z = 1 := by rw [← map_mul, z_mul_z, map_one]
  rw [skew_factored, he.eq, mul_assoc]
  have h : e * (1 + basisQ z) = 0 := by
    rw [e, sub_mul, one_mul, mul_add, mul_one, hz, add_comm, sub_self]
  rw [h, mul_zero]

private theorem quaternionAdjacency_square :
    quaternionAdjacency * quaternionAdjacency = (54 : ℝ) • (rowRegular z - 1) := by
  have h := congrArg rowGroupRing quaternion_skew_square
  simp only [map_mul, rowGroupRing_skew, map_nsmul, map_sub, rowGroupRing_basis, map_one] at h
  simpa only [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat] using h

private theorem quaternionAdjacency_annihilates :
    quaternionAdjacency * (1 + rowRegular z) = 0 := by
  simpa only [map_mul, rowGroupRing_skew, map_add, rowGroupRing_basis, map_one, map_zero]
    using congrArg rowGroupRing skew_annihilates

private theorem row_z_square : rowRegular z * rowRegular z = 1 := by
  change rowRepresentation z * rowRepresentation z = 1
  rw [← map_mul, z_mul_z, map_one]

private theorem row_z_commute : Commute (rowRegular z) quaternionAdjacency := by
  have h (g : Q) : Commute (rowRegular z) (rowRegular g) :=
    Commute.map (M := Q) (h := (Subgroup.mem_center_iff.mp z_central g).symm) rowRepresentation
  unfold quaternionAdjacency
  apply Commute.sum_right
  intro i _
  apply Commute.sum_right
  intro j _
  apply Commute.sum_right
  intro k _
  exact (h _).sub_right (h _)

open scoped Matrix.Norms.Operator in
theorem quaternion_exp_at_tau :
    exp ((Real.pi / (6 * Real.sqrt 3)) • quaternionAdjacency) = rowRegular z := by
  let c : ℝ := 6 * Real.sqrt 3
  let B : RealMatrix := c⁻¹ • quaternionAdjacency
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hc2 : c * c = 108 := by
    dsimp [c]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hscalar : c⁻¹ * c⁻¹ * 54 = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, hc2]
    norm_num
  have hA : quaternionAdjacency * rowRegular z = -quaternionAdjacency := by
    have h := quaternionAdjacency_annihilates
    rw [mul_add, mul_one] at h
    exact eq_neg_of_add_eq_zero_right h
  have hbz : B * rowRegular z = -B := by
    dsimp only [B]
    rw [smul_mul_assoc, hA, smul_neg]
  have hzb : rowRegular z * B = -B := by
    have h : Commute (rowRegular z) B := row_z_commute.smul_right c⁻¹
    rw [h.eq, hbz]
  have hbb : B * B = (2 : ℝ)⁻¹ • (rowRegular z - 1) := by
    dsimp only [B]
    rw [smul_mul_smul_comm, quaternionAdjacency_square, smul_smul, hscalar]
  change exp ((Real.pi / c) • quaternionAdjacency) = rowRegular z
  rw [div_eq_mul_inv, ← smul_smul]
  exact exp_pi_smul_of_involution _ _ row_z_square hbz hzb hbb

end
end D5.S3.Quantum.Dynamics.CayleyMultipleStateTransfer.Quaternion
