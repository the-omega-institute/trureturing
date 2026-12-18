/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/SeamDensity
   generality: G
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/SeamDensity
   mirror-E: none(waiver:projective-seam-jacobian-and-density)
   anchors: []
   utility: none
   digest: The oriented projective Jacobian and the pullback of the scalar density formula. -/
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fin.Tuple.Reflection

open Matrix
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.SeamDensity
noncomputable section

def affine (u : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![u 0,u 1,u 2,1-u 0-u 1-u 2]

def columnSum (A : Matrix (Fin 4) (Fin 4) ℝ) (j : Fin 4) : ℝ :=
  A 0 j + A 1 j + A 2 j + A 3 j

def sum4 (v : Fin 4 → ℝ) : ℝ := v 0 + v 1 + v 2 + v 3

def denom (A : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 3 → ℝ) : ℝ :=
  sum4 (A *ᵥ affine u)

def project (A : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (A *ᵥ affine u) (i.castSucc) / denom A u

def slope (A : Matrix (Fin 4) (Fin 4) ℝ) (j : Fin 3) : ℝ :=
  columnSum A j.castSucc - columnSum A 3

def numerator (A : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => A i.castSucc j.castSucc - A i.castSucc 3 - project A u i * slope A j

def jacobian (A : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (denom A u)⁻¹ • numerator A u

def basis (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![x 0, 1, 0, 0; x 1, 0, 1, 0; x 2, 0, 0, 1; x 3, -1, -1, -1]

theorem basis_det (x : Fin 4 → ℝ) : (basis x).det = -sum4 x := by
  rw [det_succ_column_zero]
  simp [Fin.sum_univ_succ, det_fin_three, basis, submatrix_apply]
  change -x 0 + (x 1 * (-1) + (x 2 * (-1) + (-1)^3 * x 3 * 1)) = -sum4 x
  unfold sum4
  ring

private def seamBlock (A : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 3 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (fromBlocks (fun (_ _ : Fin 1) => denom A u) (fun (_ : Fin 1) j => slope A j)
    (0 : Matrix (Fin 3) (Fin 1) ℝ) (numerator A u)).submatrix
    (finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4).symm
    (finSumFinEquiv : Fin 1 ⊕ Fin 3 ≃ Fin 4).symm

private theorem block_det (A : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 3 → ℝ) :
    (seamBlock A u).det = denom A u * (numerator A u).det := by
  rw [seamBlock, det_submatrix_equiv_self]
  let a : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => denom A u
  let b : Matrix (Fin 1) (Fin 3) ℝ := fun _ j => slope A j
  change (fromBlocks a b (0 : Matrix (Fin 3) (Fin 1) ℝ) (numerator A u)).det = _
  rw [det_fromBlocks_zero₂₁, det_fin_one]

private theorem affine_project (A : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 3 → ℝ)
    (h : denom A u ≠ 0) :
    affine (project A u) = fun i => (A *ᵥ affine u) i / denom A u := by
  ext i
  fin_cases i
  · rfl
  · rfl
  · rfl
  · change 1 - (A *ᵥ affine u) 0 / denom A u - (A *ᵥ affine u) 1 / denom A u -
        (A *ᵥ affine u) 2 / denom A u = (A *ᵥ affine u) 3 / denom A u
    field_simp
    unfold denom sum4
    ring

private theorem transform (A : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 3 → ℝ)
    (h : denom A u ≠ 0) :
    A * basis (affine u) = basis (affine (project A u)) * seamBlock A u := by
  have be : seamBlock A u =
      !![denom A u, slope A 0, slope A 1, slope A 2;
        0, numerator A u 0 0, numerator A u 0 1, numerator A u 0 2;
        0, numerator A u 1 0, numerator A u 1 1, numerator A u 1 2;
        0, numerator A u 2 0, numerator A u 2 1, numerator A u 2 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have q (i : Fin 4) :
      (affine (project A u)) i * denom A u = (A *ᵥ affine u) i := by
    rw [affine_project A u h]
    exact div_mul_cancel₀ _ h
  have c (i : Fin 4) : (A * basis (affine u)) i 0 = (A *ᵥ affine u) i := by
    simp [Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_succ, basis]
  ext i j
  fin_cases j
  · change (A * basis (affine u)) i 0 = (basis (affine (project A u)) * seamBlock A u) i 0
    rw [c, ← q, be, Matrix.mul_apply]
    fin_cases i <;> simp [Fin.sum_univ_succ, basis]
  · rw [be]
    fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, basis, numerator, affine,
      slope, columnSum] <;> ring
  · rw [be]
    fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, basis, numerator, affine,
      slope, columnSum] <;> ring
  · rw [be]
    fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_succ, basis, numerator, affine,
      slope, columnSum] <;> ring

theorem jacobian_det (A : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 3 → ℝ) (h : denom A u ≠ 0) :
    (jacobian A u).det = A.det / (denom A u)^4 := by
  have p : sum4 (affine u) = 1 := by simp [sum4, affine]
  have q : sum4 (affine (project A u)) = 1 := by simp [sum4, affine]
  have e := congrArg Matrix.det (transform A u h)
  rw [det_mul, det_mul, basis_det, basis_det, p, q, block_det] at e
  have e' : A.det = denom A u * (numerator A u).det := by linarith
  rw [jacobian, det_smul, Fintype.card_fin, e']
  field_simp


def timeNorm (G : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 3 → ℝ) : ℝ :=
  - dotProduct (affine u) (G *ᵥ affine u)

def density (G : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (-G.det) / (timeNorm G u)^2

private theorem timeNorm_pullback (A G : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 3 → ℝ)
    (h : denom A u ≠ 0) :
    timeNorm G (project A u) =
      timeNorm (Aᵀ * G * A) u / (denom A u)^2 := by
  have hv : affine (project A u) = (denom A u)⁻¹ • (A *ᵥ affine u) := by
    rw [affine_project A u h]
    funext i
    simp [div_eq_inv_mul]
  have hg : dotProduct (affine u) ((Aᵀ * G * A) *ᵥ affine u) =
      dotProduct (A *ᵥ affine u) (G *ᵥ (A *ᵥ affine u)) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec, dotProduct_comm]
  rw [timeNorm, hv, mulVec_smul, smul_dotProduct, dotProduct_smul, timeNorm, hg]
  simp [div_eq_mul_inv]
  ring

/-- With positive projective denominator and positive normalization energy,
the affine target ray equals the linear image of the normalized source ray. -/
theorem normalized_point (A G : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 3 → ℝ)
    (hd : 0 < denom A u) (ht : 0 < timeNorm (Aᵀ * G * A) u) (i : Fin 4) :
    affine (project A u) i / Real.sqrt (timeNorm G (project A u)) =
      (A *ᵥ affine u) i / Real.sqrt (timeNorm (Aᵀ * G * A) u) := by
  rw [affine_project A u hd.ne', timeNorm_pullback A G u hd.ne',
    Real.sqrt_div ht.le, Real.sqrt_sq hd.le]
  field_simp

/-- Pull back the scalar density formula using the absolute Jacobian. In a
Lorentzian form of signature (3,1), this represents hyperbolic volume on
charts contained in the chosen sheet of the unit timelike hyperboloid. -/
theorem density_pullback (A G : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 3 → ℝ)
    (h : denom A u ≠ 0) (ha : A.det ≠ 0)
    (ht : timeNorm (Aᵀ * G * A) u ≠ 0) :
    density G (project A u) * |(jacobian A u).det| = density (Aᵀ * G * A) u := by
  have e : -(Aᵀ * G * A).det = A.det^2 * -G.det := by
    rw [det_mul, det_mul, det_transpose]
    ring
  rw [density, density, jacobian_det A u h, timeNorm_pullback A G u h, e,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ (denom A u)^4)]
  field_simp

private theorem along_num (A : Matrix (Fin 4) (Fin 4) ℝ) (u v : Fin 3 → ℝ)
    (i : Fin 3) (t : ℝ) :
    (A *ᵥ affine (u + t • v)) i.castSucc =
      (A *ᵥ affine u) i.castSucc +
        (∑ j : Fin 3, (A i.castSucc j.castSucc - A i.castSucc 3) * v j) * t := by
  simp [mulVec, dotProduct, Fin.sum_univ_succ, affine]
  ring

private theorem along_den (A : Matrix (Fin 4) (Fin 4) ℝ) (u v : Fin 3 → ℝ) (t : ℝ) :
    denom A (u + t • v) = denom A u + (∑ j : Fin 3, slope A j * v j) * t := by
  simp [denom, sum4, slope, columnSum, mulVec, dotProduct, Fin.sum_univ_succ, affine]
  ring

/-- The stated Jacobian acts as the actual derivative along every line in chart coordinates. -/
private theorem directional_deriv (A : Matrix (Fin 4) (Fin 4) ℝ) (u v : Fin 3 → ℝ) (i : Fin 3)
    (h : denom A u ≠ 0) :
    HasDerivAt (fun t : ℝ => project A (u + t • v) i) ((jacobian A u *ᵥ v) i) 0 := by
  let L := ∑ j : Fin 3, (A i.castSucc j.castSucc - A i.castSucc 3) * v j
  let M := ∑ j : Fin 3, slope A j * v j
  let N := (A *ᵥ affine u) i.castSucc
  let D := denom A u
  have dL : HasDerivAt (fun t : ℝ => N + L * t) L 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul L).const_add N
  have dM : HasDerivAt (fun t : ℝ => D + M * t) M 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul M).const_add D
  have hd : D + M * 0 ≠ 0 := by simpa [D] using h
  have H := dL.div dM hd
  convert H using 1
  · funext t
    rw [project, along_num, along_den]
    rfl
  · simp only [mul_zero, add_zero]
    change (∑ j : Fin 3, D⁻¹ * (A i.castSucc j.castSucc - A i.castSucc 3 -
      N / D * slope A j) * v j) = (L * D - N * M) / D ^ 2
    have es : (∑ j : Fin 3, D⁻¹ * (A i.castSucc j.castSucc - A i.castSucc 3 -
        N / D * slope A j) * v j) = D⁻¹ * L - (D⁻¹ * (N / D)) * M := by
      dsimp only [L, M]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [es]
    have hD : D ≠ 0 := h
    field_simp

private theorem differentiable_project (A : Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 3 → ℝ)
    (h : denom A u ≠ 0) : DifferentiableAt ℝ (project A) u := by
  apply differentiableAt_pi.mpr
  intro i
  have hm (k : Fin 4) : DifferentiableAt ℝ (fun v => (A *ᵥ affine v) k) u := by
    simp [mulVec, dotProduct, Fin.sum_univ_succ, affine]
    fun_prop
  have hd : DifferentiableAt ℝ (denom A) u := by
    apply ((hm 0).add (hm 1) |>.add (hm 2)).add (hm 3)
  rw [show (fun x => project A x i) =
      (fun x => (A *ᵥ affine x) i.castSucc) * (denom A)⁻¹ by
      funext x
      simp [project, div_eq_mul_inv]]
  exact (hm i.castSucc).mul (hd.inv h)

/-- The actual Fréchet derivative, evaluated on any tangent vector,
is the matrix whose determinant enters the seam-density identity. -/
theorem fderiv_eq_jacobian (A : Matrix (Fin 4) (Fin 4) ℝ) (u v : Fin 3 → ℝ)
    (h : denom A u ≠ 0) :
    fderiv ℝ (project A) u v = jacobian A u *ᵥ v := by
  have hl : HasDerivAt (fun t : ℝ => u + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add u
  have hf : HasFDerivAt (project A) (fderiv ℝ (project A) u) ((fun t : ℝ => u+t • v) 0) := by
    simpa using (differentiable_project A u h).hasFDerivAt
  have hc := hf.comp_hasDerivAt 0 hl
  funext i
  let e : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hp := e.hasFDerivAt.comp_hasDerivAt 0 hc
  exact hp.unique (directional_deriv A u v i h)


end
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.SeamDensity
