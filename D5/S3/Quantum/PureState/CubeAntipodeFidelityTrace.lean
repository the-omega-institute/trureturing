/- GID: D5/S3/Quantum/PureState/CubeAntipodeFidelityTrace
   generality: I
   mirror-B: D5/B/S3/Quantum/PureState/CubeAntipodeFidelityTrace
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The eight cube rays restrict Kraus rows and their trace equations are injective. -/

import D5.S3.Quantum.PureState.CubeAntipodeOptimality
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Logic.Equiv.Fin.Basic

open scoped ComplexConjugate Matrix

set_option autoImplicit false

namespace D5.S3.Quantum.PureState.CubeAntipodeFidelity

open CubeAntipodeInstruments.Five (a b za zb)

/-- The four monomial coefficient pairs in the order used by the trace witness. -/
private def coefficients : Fin 4 → Matrix (Fin 2) (Fin 6) ℤ :=
  ![a, zb, b, za]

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
    (hne : u ≠ v)
    (huq : u^2 - 4*u + 1 = 0) (hvq : v^2 - 4*v + 1 = 0)
    (hu : residueConstraints p q u) (hv : residueConstraints p q v) :
    p = ![p 0,p 1,0,-4*q 0,p 0-4*q 5,p 1] ∧
    q = ![q 0,-4*p 0+q 5,-4*p 1,0,q 0,q 5] := by
  have hun : u ≠ 0 := by
    intro hz
    subst u
    norm_num at huq
  have hvn : v ≠ 0 := by
    intro hz
    subst v
    norm_num at hvq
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


open D5.S3.Quantum.PureState.CubeAntipodeOptimality (CubePromise four_values samples)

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
  exact cubeResidue_coefficient_span hne (by exact_mod_cast hqL') (by exact_mod_cast hqH')
    (residue_constraints_of_cube p q law low hl hqL)
    (residue_constraints_of_cube p q law high hh hqH)

private noncomputable def basisMatrix (a : Fin 4) : Matrix (Fin 2) (Fin 6) ℂ :=
  (coefficients a).map (Int.castRingHom ℂ)

private noncomputable def gramEffect (G : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 6) (Fin 6) ℂ :=
  ∑ a, ∑ b, G a b • ((basisMatrix a).conjTranspose * basisMatrix b)

private def coefficientPair : Fin 16 ≃ Fin 4 × Fin 4 := (finProdFinEquiv (m := 4) (n := 4)).symm
private def monomialPair (r : Fin 36) : Fin 6 × Fin 6 := finProdFinEquiv.symm r

private theorem trace_entry (i : Fin 36) (j : Fin 16) :
    (traceEquations.map (Int.castRingHom ℂ)) i j =
      (((basisMatrix (coefficientPair j).1).conjTranspose) *
        basisMatrix (coefficientPair j).2) (monomialPair i).1 (monomialPair i).2 := by
  have hi : Fin.ofNat 6 (i.val / 6) = (monomialPair i).1 := by
    apply Fin.ext
    change (i.val / 6) % 6 = i.val / 6
    omega
  have hj : Fin.ofNat 4 (j.val / 4) = (coefficientPair j).1 := by
    apply Fin.ext
    change (j.val / 4) % 4 = j.val / 4
    omega
  have hi₂ : Fin.ofNat 6 i.val = (monomialPair i).2 := rfl
  have hj₂ : Fin.ofNat 4 j.val = (coefficientPair j).2 := rfl
  simp only [Matrix.map_apply, traceEquations, Int.cast_sum, Int.cast_mul, hi, hj, hi₂, hj₂,
    Matrix.mul_apply, Matrix.conjTranspose_apply, basisMatrix, Int.coe_castRingHom,
    star_intCast]

private theorem trace_acts (G : Matrix (Fin 4) (Fin 4) ℂ) (i : Fin 36) :
    ((traceEquations.map (Int.castRingHom ℂ)).mulVec
      (fun j => G (coefficientPair j).1 (coefficientPair j).2)) i =
        gramEffect G (monomialPair i).1 (monomialPair i).2 := by
  simp only [Matrix.mulVec, dotProduct, trace_entry, gramEffect, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  let term (p : Fin 4 × Fin 4) :=
    ((basisMatrix p.1).conjTranspose * basisMatrix p.2) (monomialPair i).1
      (monomialPair i).2 * G p.1 p.2
  change (∑ k : Fin 16, term (coefficientPair k)) =
    ∑ a : Fin 4, ∑ b : Fin 4, G a b *
      ((basisMatrix a).conjTranspose * basisMatrix b) (monomialPair i).1 (monomialPair i).2
  have hb : (∑ k : Fin 16, term (coefficientPair k)) = (∑ p : Fin 4 × Fin 4, term p) :=
    coefficientPair.sum_comp term
  have hprod : (∑ p : Fin 4 × Fin 4, term p) =
      ∑ a : Fin 4, ∑ b : Fin 4, term (a, b) :=
    Fintype.sum_prod_type' (fun (a b : Fin 4) => term (a, b))
  have hcomm : (∑ a : Fin 4, ∑ b : Fin 4, term (a, b)) =
      ∑ a : Fin 4, ∑ b : Fin 4, G a b *
        ((basisMatrix a).conjTranspose * basisMatrix b) (monomialPair i).1 (monomialPair i).2 := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    exact mul_comm _ _
  exact hb.trans (hprod.trans hcomm)

/-- Equality of the two trace effects fixes every coefficient in the Kraus Gram matrix. -/
private theorem gramEffect_injective : Function.Injective gramEffect := by
  intro G H h
  have hv : (fun j : Fin 16 => G (coefficientPair j).1 (coefficientPair j).2) =
      (fun j : Fin 16 => H (coefficientPair j).1 (coefficientPair j).2) := by
    apply traceEquations_injective
    funext i
    rw [trace_acts, trace_acts, h]
  ext a b
  have he := congrFun hv (finProdFinEquiv (a,b))
  simpa [coefficientPair] using he

private theorem expand {ι : Type*} [Fintype ι]
    (basis : Fin 4 → Matrix (Fin 2) (Fin 6) ℂ) (X : Matrix (Fin 6) (Fin 6) ℂ)
    (c : ι → Fin 4 → ℂ) :
    (∑ r, (∑ a, c r a • basis a) * X * (∑ b, c r b • basis b).conjTranspose) =
      ∑ a, ∑ b, (∑ r, c r a * conj (c r b)) • (basis a * X * (basis b).conjTranspose) := by
  simp_rw [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_smul]

/-- The completely positive action depends on the Gram matrix of the Kraus
coordinates in the fixed four-matrix span. -/
private theorem krausAction_eq_of_coefficientGram {κ τ : Type*} [Fintype κ] [Fintype τ]
    (basis : Fin 4 → Matrix (Fin 2) (Fin 6) ℂ)
    (p : κ → Fin 4 → ℂ) (q : τ → Fin 4 → ℂ)
    (h : ∀ a b, (∑ r, p r a * conj (p r b)) = ∑ r, q r a * conj (q r b))
    (X : Matrix (Fin 6) (Fin 6) ℂ) :
    (∑ r, (∑ a, p r a • basis a) * X * (∑ b, p r b • basis b).conjTranspose) =
      ∑ r, (∑ a, q r a • basis a) * X * (∑ b, q r b • basis b).conjTranspose := by
  rw [expand basis X p, expand basis X q]
  simp_rw [h]


private noncomputable def traceGram {ι : Type*} [Fintype ι] (c : ι → Fin 4 → ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  fun a b => ∑ r, conj (c r a) * c r b

private theorem effect_eq_gramEffect {ι : Type*} [Fintype ι] (c : ι → Fin 4 → ℂ) :
    (∑ r : ι, (∑ a, c r a • basisMatrix a).conjTranspose * (∑ b, c r b • basisMatrix b)) =
      gramEffect (traceGram c) := by
  simp_rw [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  exact Finset.sum_smul.symm

/-- On the cube coefficient span, the trace effect determines the whole Kraus action. -/
private theorem krausAction_eq_of_effect {κ τ : Type*} [Fintype κ] [Fintype τ]
    (p : κ → Fin 4 → ℂ) (q : τ → Fin 4 → ℂ)
    (h : gramEffect (traceGram p) = gramEffect (traceGram q))
    (X : Matrix (Fin 6) (Fin 6) ℂ) :
    (∑ r, (∑ a, p r a • basisMatrix a) * X * (∑ b, p r b • basisMatrix b).conjTranspose) =
      ∑ r, (∑ a, q r a • basisMatrix a) * X * (∑ b, q r b • basisMatrix b).conjTranspose := by
  have he := gramEffect_injective h
  apply krausAction_eq_of_coefficientGram
  intro a b
  have hab := congrFun (congrFun he b) a
  change (∑ r, conj (p r b) * p r a) = ∑ r, conj (q r b) * q r a at hab
  simpa only [mul_comm] using hab

private noncomputable def monomialCoordinate (R : Matrix (Fin 2) (Fin 6) ℂ) : Fin 4 → ℂ :=
  ![R 0 0, R 1 5, R 1 0, R 0 1]

/-- A promised monomial Kraus row is a linear combination of the four basis matrices. -/
private theorem matrix_eq_of_cube {R : Matrix (Fin 2) (Fin 6) ℂ}
    (hp : ∀ z u, CubePromise z u →
      (u : ℂ) * quintic (R 1) z + z * quintic (R 0) z = 0) :
    R = ∑ a, monomialCoordinate R a • basisMatrix a := by
  obtain ⟨h₀,h₁⟩ := cubeKraus_coefficient_span hp
  have hrow₀ (j : Fin 6) := congrFun h₀ j
  have hrow₁ (j : Fin 6) := congrFun h₁ j
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [monomialCoordinate, basisMatrix, coefficients, a, b, za, zb, Matrix.sum_apply,
      Matrix.smul_apply, Fin.sum_univ_succ, Matrix.of_apply, Int.coe_castRingHom,
      Matrix.cons_val_zero, Matrix.cons_val_succ] at *
  · exact hrow₀ 2
  · have h : R 0 3 = -(4 * R 1 0) := hrow₀ 3
    simpa only [mul_comm (4 : ℂ)] using h
  · have h : R 0 4 = R 0 0 - 4 * R 1 5 := hrow₀ 4
    simpa only [sub_eq_add_neg, mul_comm (4 : ℂ)] using h
  · exact hrow₀ 5
  · have h : R 1 1 = -(4 * R 0 0) + R 1 5 := hrow₁ 1
    simpa only [mul_comm (4 : ℂ)] using h
  · have h : R 1 2 = -(4 * R 0 1) := hrow₁ 2
    simpa only [mul_comm (4 : ℂ)] using h
  · exact hrow₁ 3
  · exact hrow₁ 4


/-- Two families satisfying the cube promises with the same effect
induce the same completely positive action in the monomial coordinates. -/
theorem cubeKraus_actions_eq {κ τ : Type*} [Fintype κ] [Fintype τ]
    (K : κ → Matrix (Fin 2) (Fin 6) ℂ) (L : τ → Matrix (Fin 2) (Fin 6) ℂ)
    (hK : ∀ r z u, CubePromise z u → (u : ℂ) * quintic (K r 1) z + z * quintic (K r 0) z = 0)
    (hL : ∀ r z u, CubePromise z u → (u : ℂ) * quintic (L r 1) z + z * quintic (L r 0) z = 0)
    (h : (∑ r, (K r).conjTranspose * K r) = ∑ r, (L r).conjTranspose * L r)
    (X : Matrix (Fin 6) (Fin 6) ℂ) :
    (∑ r, K r * X * (K r).conjTranspose) = ∑ r, L r * X * (L r).conjTranspose := by
  let p (r : κ) := monomialCoordinate (K r)
  let q (r : τ) := monomialCoordinate (L r)
  have hp (r : κ) : K r = ∑ a, p r a • basisMatrix a := matrix_eq_of_cube (hK r)
  have hq (r : τ) : L r = ∑ a, q r a • basisMatrix a := matrix_eq_of_cube (hL r)
  simp_rw [hp, hq] at h ⊢
  rw [effect_eq_gramEffect p, effect_eq_gramEffect q] at h
  exact krausAction_eq_of_effect p q h X

end D5.S3.Quantum.PureState.CubeAntipodeFidelity
