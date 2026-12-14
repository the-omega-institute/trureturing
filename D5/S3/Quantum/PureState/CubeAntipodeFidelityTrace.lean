/- GID: D5/S3/Quantum/PureState/CubeAntipodeFidelityTrace
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The eight cube rays restrict Kraus rows and their trace equations are injective. -/

import D5.S3.Quantum.PureState.CubeAntipodeOptimality
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

open scoped Matrix

set_option autoImplicit false

namespace D5.S3.Quantum.PureState.CubeAntipodeFidelity

/-- The four monomial coefficient pairs in the order used by the trace witness. -/
private def coefficients : Fin 4 → Matrix (Fin 2) (Fin 6) ℤ :=
  ![!![1,0,0,0,1,0; 0,-4,0,0,0,0],
    !![0,0,0,0,-4,0; 0,1,0,0,0,1],
    !![0,0,0,-4,0,0; 1,0,0,0,1,0],
    !![0,1,0,0,0,1; 0,0,-4,0,0,0]]

/-- The monomial trace equations in row-major order. -/
private def traceEquations : Matrix (Fin 36) (Fin 16) ℤ := fun i j =>
  ∑ t : Fin 2,
    coefficients (Fin.ofNat 4 (j.val / 4)) t (Fin.ofNat 6 (i.val / 6)) *
    coefficients (Fin.ofNat 4 j.val) t (Fin.ofNat 6 i.val)

private def selectedRows : Fin 16 → Fin 36 :=
  ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 21, 22]

/-- An integral witness for sixteen times the inverse of the selected minor. -/
private def scaledLeftInverse : Matrix (Fin 16) (Fin 16) ℤ :=
  ![![16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0],
    ![4, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1],
    ![64, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 4, 0, 0, -4, 0],
    ![16, 0, 0, 0, -16, 0, 0, 0, 0, 0, 0, 16, 0, -1, 0, 0],
    ![0, 0, 0, -16, 0, 0, 15, 0, 0, 0, 1, 0, -1, 0, 0, 0],
    ![0, 4, 0, 0, 0, 60, 0, 0, -4, 0, 0, 0, 0, 0, 0, -4],
    ![0, -4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, -1, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 4, 0, 0, 0, -4, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0]]

private def traceMinor : Matrix (Fin 16) (Fin 16) ℤ :=
  traceEquations.submatrix selectedRows id

set_option maxRecDepth 5000 in
private theorem verifyTraceCertificate :
    ∀ i j : Fin 16, (scaledLeftInverse * traceMinor) i j = if i=j then 16 else 0 := by
  decide +kernel

private theorem complexTraceMinor_exact :
    (scaledLeftInverse.map (Int.castRingHom ℂ)) * (traceMinor.map (Int.castRingHom ℂ)) =
      (16 : ℂ) • (1 : Matrix (Fin 16) (Fin 16) ℂ) := by
  rw [← Matrix.map_mul (f := Int.castRingHom ℂ)]
  ext i j
  rw [Matrix.map_apply, verifyTraceCertificate, Matrix.smul_apply, Matrix.one_apply]
  split <;> simp_all

/-- The trace equations determine the coefficient vector over the complex numbers. -/
theorem traceEquations_injective :
    Function.Injective ((traceEquations.map (Int.castRingHom ℂ)).mulVec) := by
  intro x y h
  have hsubset : (traceMinor.map (Int.castRingHom ℂ)).mulVec x =
      (traceMinor.map (Int.castRingHom ℂ)).mulVec y := by
    funext i
    exact congrFun h (selectedRows i)
  have hscaled := congrArg (scaledLeftInverse.map (Int.castRingHom ℂ)).mulVec hsubset
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, complexTraceMinor_exact,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec] at hscaled
  funext i
  exact mul_left_cancel₀ (by norm_num : (16 : ℂ) ≠ 0) (congrFun hscaled i)

private theorem affine_two_roots {u v a b : ℂ} (hne : u ≠ v)
    (hu : a + u*b = 0) (hv : a + v*b = 0) : a = 0 ∧ b = 0 := by
  have hzero : (u-v)*b = 0 := by linear_combination hu-hv
  have hb := (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hne)
  exact ⟨by simpa [hb] using hu, hb⟩

/-- The four residue coefficients of uQ + zP modulo z⁴ - u² vanish. -/
private def residueConstraints (p q : Fin 6 → ℂ) (u : ℂ) : Prop :=
  u * (q 0 + u^2 * q 4) + u^2 * p 3 = 0 ∧
  u * (q 1 + u^2 * q 5) + p 0 + u^2 * p 4 = 0 ∧
  u * q 2 + p 1 + u^2 * p 5 = 0 ∧
  u * q 3 + p 2 = 0

private theorem residue_affine {p q : Fin 6 → ℂ} {u : ℂ}
    (hne : u ≠ 0) (hquad : u^2 - 4*u + 1 = 0)
    (h : residueConstraints p q u) :
    q 0 - q 4 + u*(4*q 4+p 3) = 0 ∧
    p 0 - p 4 - 4*q 5 + u*(q 1+15*q 5+4*p 4) = 0 ∧
    p 1 - p 5 + u*(q 2 + 4*p 5) = 0 ∧ p 2 + u*q 3 = 0 := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := h
  have h₀' : q 0 + u^2*q 4 + u*p 3 = 0 := by
    apply (mul_eq_zero.mp (show u*(q 0 + u^2*q 4 + u*p 3) = 0 by
      linear_combination h₀)).resolve_left hne
  refine ⟨?_,?_,?_,?_⟩
  · linear_combination h₀' - q 4 * hquad
  · linear_combination h₁ - (q 5*(u+4) + p 4) * hquad
  · linear_combination h₂ - p 5 * hquad
  · linear_combination h₃

/-- At both distinct cube radii, the residue conditions force the two rows
to lie in the four-dimensional coefficient span with coordinates p₀, q₅, q₀, p₁. -/
theorem cubeResidue_coefficient_span {p q : Fin 6 → ℂ} {u v : ℂ}
    (hne : u ≠ v) (hun : u ≠ 0) (hvn : v ≠ 0)
    (huq : u^2 - 4*u + 1 = 0) (hvq : v^2 - 4*v + 1 = 0)
    (hu : residueConstraints p q u) (hv : residueConstraints p q v) :
    p = ![p 0,p 1,0,-4*q 0,p 0-4*q 5,p 1] ∧
    q = ![q 0,-4*p 0+q 5,-4*p 1,0,q 0,q 5] := by
  obtain ⟨u₀,u₁,u₂,u₃⟩ := residue_affine hun huq hu
  obtain ⟨v₀,v₁,v₂,v₃⟩ := residue_affine hvn hvq hv
  obtain ⟨z₀,w₀⟩ := affine_two_roots hne u₀ v₀
  obtain ⟨z₁,w₁⟩ := affine_two_roots hne u₁ v₁
  obtain ⟨z₂,w₂⟩ := affine_two_roots hne u₂ v₂
  obtain ⟨z₃,w₃⟩ := affine_two_roots hne u₃ v₃
  constructor
  · funext i
    fin_cases i <;> simp
    · exact z₃
    · linear_combination w₀ + 4*z₀
    · linear_combination -z₁
    · linear_combination -z₂
  · funext i
    fin_cases i <;> simp
    · linear_combination w₁ + 4*z₁
    · linear_combination w₂ + 4*z₂
    · exact w₃
    · linear_combination -z₀


open D5.S3.Quantum.PureState.CubeAntipodeOptimality (CubePromise)
open private four_values samples from D5.S3.Quantum.PureState.CubeAntipodeOptimality

/-- Evaluate one undivided Kraus row in unnormalized monomial coordinates. -/
noncomputable def quintic (p : Fin 6 → ℂ) (z : ℂ) : ℂ :=
  p 0 + p 1*z + p 2*z^2 + p 3*z^3 + p 4*z^4 + p 5*z^5

private theorem reduce_quintic_antipode (p q : Fin 6 → ℂ) (u z : ℂ)
    (h : u * quintic q z + z * quintic p z = 0) (hfour : z^4 = u^2) :
    u * (q 0 + u^2 * q 4) + u^2 * p 3 +
      (u * (q 1 + u^2 * q 5) + p 0 + u^2 * p 4) * z +
      (u * q 2 + p 1 + u^2 * p 5) * z^2 + (u * q 3 + p 2) * z^3 = 0 := by
  unfold quintic at h
  linear_combination h - (u * q 4 + u * q 5 * z + p 3 + p 4 * z + p 5 * z^2) * hfour

private theorem residue_constraints_of_cube (p q : Fin 6 → ℂ)
    (law : ∀ z u, CubePromise z u → (u : ℂ) * quintic q z + z * quintic p z = 0)
    (u : ℝ) (hu : 0 < u) (hquad : 1+u^2=4*u) :
    residueConstraints p q (u : ℂ) := by
  let r := Real.sqrt u
  have hpr : 0 < r := Real.sqrt_pos.2 hu
  have hr : r^2 = u := Real.sq_sqrt hu.le
  have hn : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpr.ne'
  let a := (u : ℂ) * (q 0 + (u : ℂ)^2 * q 4) + (u : ℂ)^2 * p 3
  let b := (u : ℂ) * (q 1 + (u : ℂ)^2 * q 5) + p 0 + (u : ℂ)^2 * p 4
  let c := (u : ℂ) * q 2 + p 1 + (u : ℂ)^2 * p 5
  let e := (u : ℂ) * q 3 + p 2
  have he (z : ℂ) (hz : z = r ∨ z = -(r : ℂ) ∨ z = Complex.I*r ∨ z = -Complex.I*r) :
      a + b*z + c*z^2 + e*z^3 = 0 := by
    have hpromised := samples u r hpr hr hquad z hz
    exact reduce_quintic_antipode p q u z (law z u hpromised) hpromised.2.2.1
  exact four_values r a b c e hn (he _ (Or.inl rfl)) (he _ (Or.inr (Or.inl rfl)))
    (he _ (Or.inr (Or.inr (Or.inl rfl)))) (he _ (Or.inr (Or.inr (Or.inr rfl))))

/-- A Kraus row satisfying all eight promises has the exact four free coefficients. -/
theorem cubeKraus_coefficient_span {p q : Fin 6 → ℂ}
    (law : ∀ z u, CubePromise z u → (u : ℂ) * quintic q z + z * quintic p z = 0) :
    p = ![p 0,p 1,0,-4*q 0,p 0-4*q 5,p 1] ∧
    q = ![q 0,-4*p 0+q 5,-4*p 1,0,q 0,q 5] := by
  let low : ℝ := 2-Real.sqrt 3
  let high : ℝ := 2+Real.sqrt 3
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hl : 0 < low := by dsimp [low]; nlinarith
  have hh : 0 < high := by dsimp [high]; linarith
  have hne : (low : ℂ) ≠ (high : ℂ) := by
    exact_mod_cast (show low ≠ high by dsimp [low, high]; linarith)
  have hqL : 1+low^2=4*low := by dsimp [low]; nlinarith only [hs]
  have hqH : 1+high^2=4*high := by dsimp [high]; nlinarith only [hs]
  have hqL' : low^2 - 4*low + 1 = 0 := by linarith only [hqL]
  have hqH' : high^2 - 4*high + 1 = 0 := by linarith only [hqH]
  exact cubeResidue_coefficient_span hne (Complex.ofReal_ne_zero.mpr hl.ne')
    (Complex.ofReal_ne_zero.mpr hh.ne') (by exact_mod_cast hqL') (by exact_mod_cast hqH')
    (residue_constraints_of_cube p q law low hl hqL)
    (residue_constraints_of_cube p q law high hh hqH)

end D5.S3.Quantum.PureState.CubeAntipodeFidelity
