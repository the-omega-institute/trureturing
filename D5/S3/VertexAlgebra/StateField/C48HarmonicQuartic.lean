/- GID: D5/S3/VertexAlgebra/StateField/C48HarmonicQuartic
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The even Gram projector gives the covariance of the cubic quartic flattening. -/

import D5.S3.VertexAlgebra.StateField.C48CasimirTrace
import D5.S3.VertexAlgebra.StateField.C48EvenPrimaryTrace
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Partial traces of the weight-four Gram projector over the complex symmetric
bilinear form on weight-three primaries. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48HarmonicQuartic

open Matrix
open scoped BigOperators Kronecker

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "Mat" => Matrix ι ι ℂ
local notation "TensorMat" => Matrix (ι × ι) (ι × ι) ℂ
local notation "n" => (Fintype.card ι : ℂ)

private def ptr : TensorMat →ₗ[ℂ] Mat where
  toFun M := Matrix.of fun i j => ∑ a, M (i, a) (j, a)
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum]

private def tensorFlip : TensorMat := Matrix.of fun p q => if p = q.swap then 1 else 0

private theorem mul_flip (M : TensorMat) (p q : ι × ι) :
    (M * (tensorFlip : TensorMat)) p q = M p q.swap := by
  simp [tensorFlip, Matrix.mul_apply, mul_ite]

private theorem flip_mul (M : TensorMat) (p q : ι × ι) :
    ((tensorFlip : TensorMat) * M) p q = M p.swap q := by
  simp [tensorFlip, Matrix.mul_apply, ite_mul, show ∀ a : ι × ι, p = a.swap ↔ a = p.swap by
    intro a; exact ⟨fun h => by rw [h, Prod.swap_swap], fun h => by rw [h, Prod.swap_swap]⟩]

private theorem flip_sq : (tensorFlip : TensorMat) * tensorFlip = 1 := by
  ext p q
  rw [mul_flip]
  simp [tensorFlip, Matrix.one_apply]

private def symProj : TensorMat := (1 / 2 : ℂ) • (1 + tensorFlip)

private theorem symProj_sq : (symProj : TensorMat) * symProj = symProj := by
  unfold symProj
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, add_mul, one_mul, mul_add, mul_one, flip_sq]
  module

omit [DecidableEq ι] in
private theorem ptr_transpose (M : TensorMat) : ptr Mᵀ = (ptr M)ᵀ := rfl

private theorem ptr_one : ptr (1 : TensorMat) = n • (1 : Mat) := by
  ext i j
  by_cases h : i = j <;> simp [ptr, Matrix.one_apply, h]

private theorem ptr_flip : ptr (tensorFlip : TensorMat) = 1 := by
  ext i j
  simp only [ptr, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, tensorFlip, Prod.swap_prod_mk,
    Prod.mk.injEq, Matrix.one_apply]
  by_cases h : i = j
  · subst j
    simp [eq_comm (a := i)]
  · simp [show ∀ a : ι, ¬(i = a ∧ a = j) from fun a ha => h (ha.1.trans ha.2), h]

private theorem ptr_symProj : ptr (symProj : TensorMat) = ((n + 1) / 2) • (1 : Mat) := by
  rw [symProj, map_smul, map_add, ptr_one, ptr_flip]
  module

omit [DecidableEq ι] in
private theorem ptr_kronecker (A D : Mat) : ptr (A ⊗ₖ D) = D.trace • A := by
  ext i j
  simp [ptr, Matrix.trace, ← Finset.mul_sum, mul_comm]

private theorem ptr_kronecker_flip (A D : Mat) : ptr ((A ⊗ₖ D) * tensorFlip) = A * D := by
  ext i j
  change (∑ a, ((A ⊗ₖ D) * (tensorFlip : TensorMat)) (i, a) (j, a)) = _
  simp only [mul_flip, Prod.swap_prod_mk, Matrix.kronecker_apply]
  rfl

private theorem ptr_kronecker_symProj (A D : Mat) :
    ptr ((A ⊗ₖ D) * symProj) = (1 / 2 : ℂ) • (D.trace • A + A * D) := by
  rw [symProj, mul_smul_comm, mul_add, mul_one, map_smul, map_add, ptr_kronecker,
    ptr_kronecker_flip]

private def bracketTensor (B : ι → Mat) : TensorMat := ∑ c, B c ⊗ₖ B c

/-- The bracket contribution to the even Gram, extended by zero on the alternating square. -/
def bracketGram (B : ι → Mat) : TensorMat := bracketTensor B * symProj

private theorem bracketTensor_comm (B : ι → Mat) :
    symProj * bracketTensor B = bracketTensor B * symProj := by
  rw [symProj, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one]
  congr 2
  ext p q
  simp only [flip_mul, mul_flip, bracketTensor, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Prod.fst_swap, Prod.snd_swap]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

omit [Fintype ι] in
private theorem symProj_transpose : (symProj : TensorMat)ᵀ = symProj := by
  simp only [symProj, transpose_smul, transpose_add, transpose_one]
  congr 2
  ext p q
  have h : q = p.swap ↔ p = q.swap := by
    constructor <;> intro e <;> rw [e, Prod.swap_swap]
  simp [tensorFlip, h]

private theorem bracketGram_transpose (B : ι → Mat) (skew : ∀ c, (B c)ᵀ = -B c) :
    (bracketGram B)ᵀ = bracketGram B := by
  have hK : (bracketTensor B)ᵀ = bracketTensor B := by
    ext p q
    simp only [transpose_apply, bracketTensor, Matrix.sum_apply, Matrix.kroneckerMap_apply]
    exact Finset.sum_congr rfl fun c _ => by
      have h (i j : ι) : B c j i = -B c i j := congrFun (congrFun (skew c) i) j
      rw [h p.1 q.1, h p.2 q.2, neg_mul_neg]
  rw [bracketGram, transpose_mul, hK, symProj_transpose, bracketTensor_comm]

omit [DecidableEq ι] in
private theorem trace_of_skew {A : Mat} (h : Aᵀ = -A) : A.trace = 0 := by
  have hdiag (a : ι) : A a a = 0 := by
    have ha : A a a = -A a a := congrFun (congrFun h a) a
    linear_combination ha / 2
  simp [Matrix.trace, hdiag]

private theorem ptr_bracketGram (B : ι → Mat) (τ : ℂ)
    (skew : ∀ c, (B c)ᵀ = -B c) (ward : (∑ c, B c * B c) = (-2 * τ) • (1 : Mat)) :
    ptr (bracketGram B) = (-τ) • (1 : Mat) := by
  simp only [bracketGram, bracketTensor, Finset.sum_mul, map_sum, ptr_kronecker_symProj,
    trace_of_skew (skew _), zero_smul, zero_add, ← Finset.smul_sum, ward, smul_smul]
  congr 1
  ring

private theorem ptr_bracketGram_sq (B : ι → Mat) (τ δ : ℂ)
    (ward : (∑ c, B c * B c) = (-2 * τ) • (1 : Mat))
    (traceWard : ∀ c d, (B c * B d).trace = (-2 * τ) * (1 : Mat) c d)
    (sandwich : ∀ d, (∑ c, B c * B d * B c) = (δ - τ) • B d) :
    ptr (bracketGram B * bracketGram B) = (τ * (3 * τ - δ)) • (1 : Mat) := by
  have hS : bracketGram B * bracketGram B = (bracketTensor B * bracketTensor B) * symProj := by
    rw [bracketGram, ← mul_assoc, mul_assoc (bracketTensor B), bracketTensor_comm]
    simp only [mul_assoc, symProj_sq]
  have htr (c : ι) :
      (∑ d, (B c * B d).trace • (B c * B d)) = (-2 * τ) • (B c * B c) := by
    simp only [traceWard, mul_smul, ← Finset.smul_sum]
    congr 1
    simp [Matrix.one_apply, ite_smul]
  have hs :
      (∑ c, ∑ d, (B c * B d) * (B c * B d)) = (δ - τ) • (∑ d, B d * B d) := by
    rw [Finset.sum_comm, Finset.smul_sum]
    simp only [← mul_assoc, ← Finset.sum_mul, sandwich, smul_mul_assoc]
  calc
    ptr (bracketGram B * bracketGram B) =
        (1 / 2 : ℂ) • ((∑ c, ∑ d, (B c * B d).trace • (B c * B d)) +
          ∑ c, ∑ d, (B c * B d) * (B c * B d)) := by
      simp only [hS, bracketTensor, Finset.sum_mul, Finset.mul_sum, ← Matrix.mul_kronecker_mul,
        map_sum, ptr_kronecker_symProj, ← Finset.smul_sum, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun c d => (B d * B c).trace • (B d * B c)),
        Finset.sum_comm (f := fun c d => (B d * B c) * (B d * B c))]
    _ = _ := by
      simp only [htr, ← Finset.smul_sum, ward, hs, smul_smul, ← add_smul]
      congr 1
      ring

private def omega : ι × ι → ℂ := fun p => (1 : Mat) p.1 p.2

private def metricTensor : TensorMat := vecMulVec omega omega

private theorem ptr_metricTensor : ptr (metricTensor : TensorMat) = 1 := by
  ext i j
  simp only [ptr, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, metricTensor,
    vecMulVec_apply, omega]
  simp [Matrix.one_apply, eq_comm (a := i)]

private theorem metricTensor_sq : (metricTensor : TensorMat) * metricTensor = n • metricTensor := by
  have dot : (omega : ι × ι → ℂ) ⬝ᵥ omega = n := by
    simp [dotProduct, omega, Matrix.one_apply, Fintype.sum_prod_type]
  rw [metricTensor, vecMulVec_mul_vecMulVec, dot, vecMulVec_smul]

private theorem mul_metricTensor (M : TensorMat) (c : ℂ) (h : M *ᵥ omega = c • omega) :
    M * metricTensor = c • metricTensor := by
  rw [metricTensor, mul_vecMulVec, h, smul_vecMulVec]

private theorem metricTensor_mul (M : TensorMat) (c : ℂ) (ht : Mᵀ = M)
    (h : M *ᵥ omega = c • omega) : metricTensor * M = c • metricTensor := by
  have hv : omega ᵥ* M = c • omega := by
    calc
      _ = omega ᵥ* Mᵀ := by rw [ht]
      _ = M *ᵥ omega := vecMul_transpose M _
      _ = _ := h
  rw [metricTensor, vecMulVec_mul, hv, vecMulVec_smul]

private theorem symProj_omega : (symProj : TensorMat) *ᵥ omega = omega := by
  have hflip : (tensorFlip : TensorMat) *ᵥ omega = omega := by
    ext p
    change (∑ q, (if p = q.swap then (1 : ℂ) else 0) * omega q) = omega p
    simp only [show ∀ q : ι × ι, p = q.swap ↔ q = p.swap by
      intro q
      exact ⟨fun h => by rw [h, Prod.swap_swap], fun h => by rw [h, Prod.swap_swap]⟩,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [omega, Matrix.one_apply, eq_comm]
  rw [symProj, smul_mulVec, add_mulVec, one_mulVec, hflip]
  module

private theorem kronecker_omega (A D : Mat) (p : ι × ι) :
    ((A ⊗ₖ D) *ᵥ omega) p = (A * Dᵀ) p.1 p.2 := by
  rcases p with ⟨i, j⟩
  simp [omega, Matrix.one_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, mul_ite,
    Matrix.mul_apply]

private theorem bracketGram_omega (B : ι → Mat) (τ : ℂ)
    (skew : ∀ c, (B c)ᵀ = -B c) (ward : (∑ c, B c * B c) = (-2 * τ) • (1 : Mat)) :
    bracketGram B *ᵥ omega = (2 * τ) • omega := by
  rw [bracketGram, ← mulVec_mulVec, symProj_omega]
  ext p
  have h := congrFun (congrFun ward p.1) p.2
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  simp only [bracketTensor, Matrix.sum_mulVec, Finset.sum_apply, kronecker_omega, skew,
    mul_neg, Matrix.neg_apply, Finset.sum_neg_distrib, Pi.smul_apply, smul_eq_mul, omega]
  linear_combination -h

/-- The ordered product-basis matrix of a four-index tensor. -/
def quarticMatrix (φ : ι → ι → ι → ι → ℂ) : TensorMat :=
  Matrix.of fun p q => φ p.1 p.2 q.1 q.2

omit [DecidableEq ι] in
private theorem sum_skew_mul_symmetric (A : Mat) (skew : Aᵀ = -A)
    (f : ι → ι → ℂ) (symm : ∀ a d, f a d = f d a) :
    (∑ a, ∑ d, A a d * f a d) = 0 := by
  have neg (a d : ι) : A d a = -A a d := congrFun (congrFun skew a) d
  have h : (∑ a, ∑ d, A a d * f a d) = -(∑ a, ∑ d, A a d * f a d) := by
    calc
      _ = ∑ a, ∑ d, A d a * f d a := Finset.sum_comm
      _ = _ := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun d _ => by rw [neg a d, symm d a, neg_mul]
  linear_combination h / 2

omit [DecidableEq ι] in
private theorem ptr_kronecker_quartic (A : Mat) (skew : Aᵀ = -A)
    (φ : ι → ι → ι → ι → ℂ) (symm : ∀ b d j a, φ b d j a = φ b a j d) :
    ptr ((A ⊗ₖ A) * quarticMatrix φ) = 0 := by
  ext i j
  change (∑ a, ((A ⊗ₖ A) * quarticMatrix φ) (i, a) (j, a)) = 0
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, quarticMatrix,
    Matrix.of_apply, mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, sum_skew_mul_symmetric A skew _ (fun a d => symm _ _ _ _),
    mul_zero, Finset.sum_const_zero]

private theorem ptr_bracketGram_quartic (B : ι → Mat) (skew : ∀ c, (B c)ᵀ = -B c)
    (φ : ι → ι → ι → ι → ℂ) (proj : symProj * quarticMatrix φ = quarticMatrix φ)
    (symm : ∀ b d j a, φ b d j a = φ b a j d) :
    ptr (bracketGram B * quarticMatrix φ) = 0 := by
  simp only [bracketGram, mul_assoc, proj, bracketTensor, Finset.sum_mul, map_sum,
    ptr_kronecker_quartic _ (skew _) _ symm, Finset.sum_const_zero]

private theorem symProj_quartic (φ : ι → ι → ι → ι → ℂ)
    (first : ∀ a b i j, φ b a i j = φ a b i j) :
    symProj * quarticMatrix φ = quarticMatrix φ := by
  have h : tensorFlip * quarticMatrix φ = quarticMatrix φ := by
    ext ⟨a, b⟩ ⟨i, j⟩
    exact (flip_mul _ _ _).trans (first a b i j)
  rw [symProj, smul_mul_assoc, add_mul, one_mul, h]
  module

private theorem quartic_omega (φ : ι → ι → ι → ι → ℂ)
    (traceFree : ∀ i j, (∑ a, φ i j a a) = 0) :
    quarticMatrix φ *ᵥ omega = 0 := by
  ext ⟨i, j⟩
  simpa [quarticMatrix, Matrix.mulVec, dotProduct, omega, Matrix.one_apply,
    Fintype.sum_prod_type, mul_ite] using traceFree i j

omit [Fintype ι] [DecidableEq ι] in
private theorem transpose_quartic (φ : ι → ι → ι → ι → ℂ)
    (pair : ∀ i j a b, φ a b i j = φ i j a b) :
    (quarticMatrix φ)ᵀ = quarticMatrix φ := by
  ext ⟨i, j⟩ ⟨a, b⟩
  exact pair i j a b

private theorem ptr_quartic_sq
    (B : ι → Mat) (φ : ι → ι → ι → ι → ℂ) (M : TensorMat) (τ δ η h s : ℂ)
    (skew : ∀ c, (B c)ᵀ = -B c)
    (ward : (∑ c, B c * B c) = (-2 * τ) • (1 : Mat))
    (traceWard : ∀ c d, (B c * B d).trace = (-2 * τ) * (1 : Mat) c d)
    (sandwich : ∀ d, (∑ c, B c * B d * B c) = (δ - τ) • B d)
    (first : ∀ a b i j, φ b a i j = φ a b i j)
    (pair : ∀ i j a b, φ a b i j = φ i j a b)
    (swapAcross : ∀ b d j a, φ b d j a = φ b a j d)
    (traceFree : ∀ i j, (∑ a, φ i j a a) = 0)
    (gram : M = bracketGram B + quarticMatrix φ + (2 * h) • symProj + s • metricTensor)
    (onMetric : 2 * τ + 2 * h + n * s = 0) (projector : M * M = η • M) :
    ptr (quarticMatrix φ * quarticMatrix φ) =
      (η * (-τ + h * (n + 1) + s) - τ * (3 * τ - δ) + 4 * h * τ -
        2 * h ^ 2 * (n + 1) + n * s ^ 2) • (1 : Mat) := by
  let S := bracketGram B
  let Φ := quarticMatrix φ
  let P : TensorMat := symProj
  let U : TensorMat := metricTensor
  have St : Sᵀ = S := bracketGram_transpose B skew
  have Pt : Pᵀ = P := symProj_transpose
  have Φt : Φᵀ = Φ := transpose_quartic φ pair
  have hSP : S * P = S := by simp [S, P, bracketGram, mul_assoc, symProj_sq]
  have hPS : P * S = S := by
    simpa only [transpose_mul, Pt, St] using congrArg Matrix.transpose hSP
  have hPΦ : P * Φ = Φ := symProj_quartic φ first
  have hΦP : Φ * P = Φ := by
    simpa only [transpose_mul, Pt, Φt] using congrArg Matrix.transpose hPΦ
  have hSU : S * U = (2 * τ) • U :=
    mul_metricTensor _ _ (bracketGram_omega B τ skew ward)
  have hUS : U * S = (2 * τ) • U :=
    metricTensor_mul _ _ St (bracketGram_omega B τ skew ward)
  have hΦo : Φ *ᵥ omega = (0 : ℂ) • omega := by simpa using quartic_omega φ traceFree
  have hΦU : Φ * U = 0 := by simpa using mul_metricTensor _ 0 hΦo
  have hUΦ : U * Φ = 0 := by simpa using metricTensor_mul _ 0 Φt hΦo
  have hPo : P *ᵥ omega = (1 : ℂ) • omega := by simpa using (symProj_omega (ι := ι))
  have hPU : P * U = U := by simpa using mul_metricTensor _ 1 hPo
  have hUP : U * P = U := by simpa using metricTensor_mul _ 1 symProj_transpose hPo
  have hPP : P * P = P := symProj_sq
  have hUU : U * U = n • U := metricTensor_sq
  have htΦ : ptr Φ = 0 := by
    ext i j
    change (∑ a, φ i a j a) = 0
    refine (Finset.sum_congr rfl fun a _ => ?_).trans (traceFree i j)
    calc
      φ i a j a = φ a i j a := first a i j a
      _ = φ a a j i := swapAcross a i j a
      _ = φ j i a a := pair j i a a
      _ = φ i j a a := first i j a a
  have htSΦ : ptr (S * Φ) = 0 := ptr_bracketGram_quartic B skew φ hPΦ swapAcross
  have htΦS : ptr (Φ * S) = 0 := by
    simpa only [← ptr_transpose, transpose_mul, St, Φt, Matrix.transpose_zero] using
      congrArg Matrix.transpose htSΦ
  have expand :
      M * M = S * S + Φ * Φ + S * Φ + Φ * S +
        (4 * h) • S + (4 * h) • Φ + (4 * h ^ 2) • P - (n * s ^ 2) • U := by
    rw [show M = S + Φ + (2 * h) • P + s • U from gram]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hSP, hPS, hPΦ, hΦP,
      hPP, hΦU, hUΦ, hSU, hUS, hPU, hUP, hUU, smul_zero, smul_smul]
    match_scalars <;> first | ring1 | linear_combination (2 * s) * onMetric
  have hp := congrArg ptr projector
  rw [expand, show M = S + Φ + (2 * h) • P + s • U from gram] at hp
  have htS : ptr S = (-τ) • (1 : Mat) := ptr_bracketGram B τ skew ward
  have htSS : ptr (S * S) = (τ * (3 * τ - δ)) • (1 : Mat) :=
    ptr_bracketGram_sq B τ δ ward traceWard sandwich
  have htP : ptr P = ((n + 1) / 2) • (1 : Mat) := ptr_symProj
  have htU : ptr U = (1 : Mat) := ptr_metricTensor
  simp only [map_add, map_sub, map_smul, htS, htSS, htΦ, htSΦ, htΦS, htP, htU, smul_zero,
    add_zero, smul_smul] at hp
  -- Collect the known scalar contributions on the identity matrix.
  have reorder :
      ptr (Φ * Φ) + (τ * (3 * τ - δ) - 4 * h * τ + 2 * h ^ 2 * (n + 1) - n * s ^ 2) •
          (1 : Mat) =
        (η * (-τ + h * (n + 1) + s)) • (1 : Mat) := by
    convert hp using 1 <;> module
  have result := eq_sub_of_add_eq reorder
  rw [← sub_smul] at result
  convert result using 2
  ring

private theorem bracketGram_entry (B : ι → Mat) (i j k l : ι) :
    bracketGram B (i, j) (k, l) =
      ((∑ c, B c i k * B c j l) + ∑ c, B c i l * B c j k) / 2 := by
  rw [bracketGram, symProj, mul_smul_comm, mul_add, mul_one]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, mul_flip, Prod.swap_prod_mk,
    bracketTensor, Matrix.sum_apply, Matrix.kronecker_apply]
  ring

private def radial (i j k l : ι) : ℂ :=
  (1 : Mat) i j * (1 : Mat) k l + (1 : Mat) i k * (1 : Mat) j l +
    (1 : Mat) i l * (1 : Mat) j k

omit [Fintype ι] in
private theorem radial_matrix : quarticMatrix (radial (ι := ι)) =
    metricTensor + (2 : ℂ) • symProj := by
  ext ⟨i, j⟩ ⟨k, l⟩
  have diag (a b c d : ι) :
      (1 : TensorMat) (a, b) (c, d) = (1 : Mat) a c * (1 : Mat) b d := by
    by_cases h : a = c <;> by_cases t : b = d <;> simp [Matrix.one_apply, h, t]
  change radial i j k l = _
  rw [show (2 : ℂ) • (symProj : TensorMat) = 1 + tensorFlip by
    rw [symProj, smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul]]
  have flipDiag : (tensorFlip : TensorMat) (i, j) (k, l) = (1 : TensorMat) (i, j) (l, k) := rfl
  simp only [radial, Matrix.add_apply, metricTensor, vecMulVec_apply, omega, flipDiag, diag]
  ring

omit [Fintype ι] in
private theorem one_entry_swap (i j : ι) : (1 : Mat) j i = (1 : Mat) i j := by
  by_cases h : j = i
  · subst j
    rfl
  · simp [h, Ne.symm h]

private theorem radial_trace (i j : ι) : (∑ a, radial i j a a) = (n + 2) * (1 : Mat) i j := by
  have cross : (∑ a, (1 : Mat) i a * (1 : Mat) j a) = (1 : Mat) i j := by
    calc
      _ = ((1 : Mat) * (1 : Mat)) i j := by
        rw [Matrix.mul_apply]
        exact Finset.sum_congr rfl fun a _ => by rw [one_entry_swap a j]
      _ = _ := by rw [mul_one]
  simp only [radial, Finset.sum_add_distrib, Matrix.one_apply_eq, mul_one, cross,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

section VOA

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open C48LowerPairTrace (LowerGrades)
open C48PrimaryGradeThree (VirasoroRelations primary mem_primary_iff splitOfRange)
open C48MixedPrimaryOPE (LocalOPE ModePairings WardContractions wedge wedge_ext W W_wedge_apply
  W_injective exteriorAdjoint mixedOperator weightFiveGram mode_factorizations
  operator_factorizations commutator_wedge)
open C48CasimirTrace (casimir evenGramResidual evenGramResidual_symmetric
  evenGramResidual_pair_trace even_primary_mode_pair)
open C48EvenPrimaryTrace (compressedMode trace_compressed_weightFour_pair)
open BorcherdsPermutations (modesOfStateField)
open LinearMap (BilinForm)

variable {V P Q R : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
  [AddCommGroup Q] [Module ℂ Q] [AddCommGroup R] [Module ℂ R]
variable {F : StateFieldVertexAlgebra V} {G : Grading F} {ω : V}
variable {form : BilinForm ℂ V} {s : BilinForm ℂ P}
variable {B : (⋀[ℂ]^2 P) →ₗ[ℂ] P} {D : (⋀[ℂ]^2 P) →ₗ[ℂ] R}

local notation "μ" => modesOfStateField F.stateField
local notation "h48" => (24192275 / 687800336 : ℂ)
local notation "τ" => (104725 / 8 : ℂ)

private theorem primaryAction_contractions [FiniteDimensional ℂ P]
    (ope : LocalOPE (Q := Q) F s B D) (b : Module.Basis ι ℂ P)
    (hn : s.Nondegenerate) (symm : s.IsSymm)
    (coord : ∀ x i, b.repr x i = s x (b i)) {t : BilinForm ℂ R}
    (hp : ModePairings ope t) (ward : WardContractions B D hn t) :
    let A i := LinearMap.toMatrix b b (ope.primaryAction (b i))
    (∑ i, A i * A i) = (-2 * τ) • (1 : Mat) ∧
      ∀ d, (∑ i, A i * A d * A i) = (48175 / 4 - τ : ℂ) • A d := by
  let A := ope.primaryAction
  let Φ := -W s
  have factor (a : P) : A a = Φ (exteriorAdjoint hn s B a) :=
    LinearMap.congr_fun (mode_factorizations ope hn t hp).1 a
  have swapAction (a x : P) : A a x = -A x a := by
    simp only [A, ope.primaryAction_apply, LocalOPE.wedge_swap a x, map_neg, neg_neg]
  have skew (a x y : P) : s (A a x) y = -s (A a y) x := by
    change s (ope.primaryAction a x) y = -s (ope.primaryAction a y) x
    rw [hp.bracket, hp.bracket, LocalOPE.wedge_swap y x, map_neg, map_neg]
  have resolve (x : P) : (∑ i, s x (b i) • b i) = x := by
    simpa only [← coord] using b.sum_repr x
  have resolve_action (a x : P) : (∑ i, s x (b i) • A a (b i)) = A a x := by
    simp only [← map_smul, ← map_sum, resolve]
  have phi_wedge (a v x : P) : Φ (wedge a v) x = s a x • v - s v x • a := by
    simp only [Φ, LinearMap.neg_apply, W_wedge_apply, neg_sub]
  -- The wedge adjoint has a half-weighted expansion over ordered pairs.
  have expand (a : P) :
      exteriorAdjoint hn s B a = (1 / 2 : ℂ) • ∑ i, wedge (b i) (A a (b i)) := by
    have injective : Function.Injective Φ := fun _ _ h => W_injective s hn (neg_injective h)
    apply injective
    rw [← factor, map_smul, map_sum]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, phi_wedge, Finset.sum_sub_distrib,
      symm.eq (b _) x, resolve_action, skew a (b _) x, neg_smul, Finset.sum_neg_distrib, resolve]
    module
  have bracket_adjoint (x : P) : B (exteriorAdjoint hn s B x) = τ • x :=
    LinearMap.congr_fun ward.bracket x
  have paired (x y : P) : (∑ i, s (A (b i) x) (A (b i) y)) = (2 * τ) * s x y := by
    have contract : (∑ i, A (b i) (A x (b i))) = (2 : ℂ) • B (exteriorAdjoint hn s B x) := by
      rw [expand, map_smul, smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul,
        map_sum]
      exact Finset.sum_congr rfl fun i _ => ope.primaryAction_apply (b i) (A x (b i))
    calc
      _ = ∑ i, s (A (b i) (A x (b i))) y := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [skew (b i) (A x (b i)) y, swapAction x (b i), map_neg, neg_neg, symm.eq (A (b i) y)]
      _ = s (∑ i, A (b i) (A x (b i))) y := (BilinForm.sum_left _ _ _ _).symm
      _ = _ := by rw [contract, bracket_adjoint, smul_smul, s.map_smul₂, smul_eq_mul]
  have square : (∑ i, A (b i) * A (b i)) = (-2 * τ) • (LinearMap.id : Module.End ℂ P) := by
    apply LinearMap.ext
    intro x
    apply (s.toDual hn).injective
    ext y
    change s ((∑ i, A (b i) * A (b i)) x) y = s ((-2 * τ) • x) y
    simp only [LinearMap.sum_apply, Module.End.mul_apply, BilinForm.sum_left, skew (b _) _ y,
      Finset.sum_neg_distrib, paired, s.map_smul₂, smul_eq_mul, neg_mul, symm.eq y x]
  -- The sandwich operator agrees with the commutator on decomposable wedges.
  let sandwichMap (i : ι) :=
    ((LinearMap.mul ℂ (Module.End ℂ P)).flip (A (b i))).comp
      ((LinearMap.mul ℂ (Module.End ℂ P) (A (b i))).comp Φ)
  have read (a v x : P) : (∑ i, s v (A (b i) x) • A (b i) a) = A a (A v x) := by
    calc
      _ = -(∑ i, s (A x v) (b i) • A a (b i)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have h : s v (A (b i) x) = s (A x v) (b i) := by
          change s v (ope.primaryAction (b i) x) = s (ope.primaryAction x v) (b i)
          rw [symm.eq v, hp.bracket, ope.primaryAction_apply, symm.eq (b i)]
        rw [h, swapAction (b i) a, smul_neg]
      _ = _ := by rw [resolve_action, swapAction x v, map_neg, neg_neg]
  have transport : -(∑ i, sandwichMap i) = Φ.comp (mixedOperator hn t B D) := by
    rw [show Φ.comp (mixedOperator hn t B D) = C48MixedPrimaryOPE.commutator A from
      (operator_factorizations ope hn t symm hp).1.symm]
    apply wedge_ext
    intro a v
    rw [commutator_wedge]
    apply LinearMap.ext
    intro x
    simp only [LinearMap.neg_apply, LinearMap.sum_apply, sandwichMap, LinearMap.comp_apply,
      LinearMap.flip_apply, LinearMap.mul_apply', Module.End.mul_apply, phi_wedge, map_sub,
      map_smul, Finset.sum_sub_distrib, read, LinearMap.sub_apply, neg_sub]
  have eigen (a : P) :
      mixedOperator hn t B D (exteriorAdjoint hn s B a) =
        (8375 / 8 : ℂ) • exteriorAdjoint hn s B a := by
    have hD : D (exteriorAdjoint hn s B a) = 0 := LinearMap.congr_fun ward.mixed a
    simp only [mixedOperator, C48MixedPrimaryOPE.bracketGram, weightFiveGram, LinearMap.add_apply,
      LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply, bracket_adjoint, hD,
      map_zero, add_zero, map_smul, smul_smul, ← add_smul]
    norm_num
  have sandwich (a : P) : (∑ i, A (b i) * A a * A (b i)) = (48175 / 4 - τ : ℂ) • A a := by
    have h := LinearMap.congr_fun transport (exteriorAdjoint hn s B a)
    simp only [LinearMap.neg_apply, LinearMap.sum_apply, sandwichMap, LinearMap.comp_apply,
      LinearMap.flip_apply, LinearMap.mul_apply', ← factor, eigen, map_smul] at h
    rw [show (48175 / 4 - τ : ℂ) = -(8375 / 8) by norm_num, neg_smul, ← h, neg_neg]
  refine ⟨?_, fun d => ?_⟩
  · simpa only [map_sum, LinearMap.toMatrix_mul, map_smul, LinearMap.toMatrix_id] using
      congrArg (LinearMap.toMatrix b b) square
  · simpa only [map_sum, LinearMap.toMatrix_mul, map_smul] using
      congrArg (LinearMap.toMatrix b b) (sandwich (b d))

/-- The actual even Gram in ordered tensor coordinates, with the primary form
on the weight-four channel induced by the ambient bilinear form. -/
def evenGramMatrix (form : BilinForm ℂ V) (ope : LocalOPE (Q := Q) F s B D)
    (b : Module.Basis ι ℂ P) : TensorMat :=
  quarticMatrix fun i j k l =>
    form (ope.iQ (ope.C (b i) (b j))) (ope.iQ (ope.C (b k) (b l)))

set_option maxHeartbeats 800000 in
-- Comparing the two matrix contractions unfolds the graded mode block and its coordinates.
/-- The compressed weight-four trace pairing makes the actual even Gram
a scaled projector on the ordered tensor basis. -/
theorem evenGramMatrix_sq_of_mode_trace [FiniteDimensional ℂ P]
    (ope : LocalOPE (Q := Q) F s B D) (b : Module.Basis ι ℂ P)
    (orth : ∀ i j, s (b i) (b j) = (1 : Mat) i j)
    (grades : LowerGrades G ω form)
    (e : (P × ℂ) ≃ₗ[ℂ] G.grade 3)
    (coords : ∀ z : P × ℂ, (e z : V) = ope.iP z.1 + z.2 • μ (-2) ω F.vacuum)
    (projection : ∀ v a, s (ope.π v) a = form v (ope.iP a))
    (conformal : ope.conformal = ω) (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (m : ℤ) (v w : V), form (μ (1 - m) ω v) w = form v (μ (m + 1) ω w))
    (highestP : ∀ a m, 0 < m → μ (m + 1) ω (ope.iP a) = 0)
    (highestQ : ∀ c m, 0 < m → μ (m + 1) ω (ope.iQ c) = 0)
    (adjP : ∀ (a : P) (m : ℤ) (v w : V),
      form (μ m (ope.iP a) v) w = -form v (μ (4 - m) (ope.iP a) w))
    (evenSymm : ∀ a b, ope.C a b = ope.C b a)
    (gradeFour : ∀ c, ope.iQ c ∈ G.grade 4)
    (tracePair : ∀ c d,
      LinearMap.trace ℂ P ((compressedMode G e (gradeFour c)).comp
        (compressedMode G e (gradeFour d))) = 1593 * form (ope.iQ c) (ope.iQ d)) :
    evenGramMatrix form ope b * evenGramMatrix form ope b = (1593 : ℂ) • evenGramMatrix form ope b := by
  let Z (c : Q) := compressedMode G e (gradeFour c)
  let M (c : Q) := LinearMap.toMatrix b b (Z c)
  have projected (z : P × ℂ) : ope.π (e z : V) = z.1 := by
    rw [coords, map_add, map_smul, ope.project_primary, ← conformal,
      ope.project_vacuum, smul_zero, add_zero]
  have mode (c : Q) (p : P) : Z c p = ope.π (μ 3 (ope.iQ c) (ope.iP p)) := by
    let x := G.modeBlock (gradeFour c) 3 3 (e (p, 0))
    change (e.symm x).1 = _
    rw [← projected (e.symm x), e.apply_symm_apply]
    change ope.π (μ 3 (ope.iQ c) (e (p, 0) : V)) = _
    rw [coords (p, 0), zero_smul, add_zero]
  have coord (x : P) (i : ι) : b.repr x i = s x (b i) := by
    calc
      b.repr x i = ∑ j, b.repr x j * (1 : Mat) j i := by
        simp [Matrix.one_apply, mul_ite]
      _ = s (∑ j, b.repr x j • b j) (b i) := by
        simp only [BilinForm.sum_left, s.map_smul₂, smul_eq_mul, orth]
      _ = s x (b i) := by rw [b.sum_repr]
  have entry (c : Q) (u v : ι) :
      M c u v = -form (ope.iQ c) (ope.iQ (ope.C (b v) (b u))) := by
    dsimp only [M]
    rw [LinearMap.toMatrix_apply, coord, mode, projection]
    exact even_primary_mode_pair ope conformal translate virAdj highestQ adjP grades highestP c _ _
  ext p q
  let c := ope.C (b p.1) (b p.2)
  let d := ope.C (b q.1) (b q.2)
  rw [Matrix.mul_apply]
  change (∑ uv : ι × ι, form (ope.iQ c) (ope.iQ (ope.C (b uv.1) (b uv.2))) *
    form (ope.iQ (ope.C (b uv.1) (b uv.2))) (ope.iQ d)) = 1593 * form (ope.iQ c) (ope.iQ d)
  rw [← tracePair c d, LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.toMatrix_comp b b b]
  change _ = Matrix.trace (M c * M d)
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [entry c, entry d, evenSymm (b v) (b u), neg_mul_neg,
    grades.symmetric.eq (ope.iQ (ope.C (b u) (b v))) (ope.iQ d)]

/-- Remove the metric-generated trace part of the actual c=48 even residual. -/
def harmonicQuartic (form : BilinForm ℂ V) (ope : LocalOPE (Q := Q) F s B D)
    (b : Module.Basis ι ℂ P) (i j k l : ι) : ℂ :=
  evenGramResidual form ope (b i) (b j) (b k) (b l) - h48 * radial i j k l

set_option maxHeartbeats 1800000 in
-- The matrix partial-trace calculation and the OPE identities share this proof.
/-- The ordered cubic contraction of the harmonic residual is a nonzero
multiple of the metric. The bracket contractions follow from the mixed primary
mode pairings and Ward identities. The even Gram projector equation is an input. -/
theorem harmonicQuartic_covariance [FiniteDimensional ℂ P]
    (ope : LocalOPE (Q := Q) F s B D)
    (b : Module.Basis ι ℂ P) (hn : s.Nondegenerate) (symm : s.IsSymm)
    (orth : ∀ i j, s (b i) (b j) = (1 : Mat) i j) (dim : Fintype.card ι = 42987519)
    (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form) (gradeOne : G.grade 1 = ⊥)
    (primaryRange : LinearMap.range ope.iP = (primary G ω form).map (G.grade 3).subtype)
    (pairing : ∀ a b, form (ope.iP a) (ope.iP b) = s a b)
    (projection : ∀ v a, s (ope.π v) a = form v (ope.iP a))
    (conformal : ope.conformal = ω) (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (m : ℤ) (v w : V), form (μ (1 - m) ω v) w = form v (μ (m + 1) ω w))
    (highestQ : ∀ c m, 0 < m → μ (m + 1) ω (ope.iQ c) = 0)
    (adjP : ∀ (a : P) (m : ℤ) (v w : V),
      form (μ m (ope.iP a) v) w = -form v (μ (4 - m) (ope.iP a) w))
    (evenSymm : ∀ a b, ope.C a b = ope.C b a)
    (vacuumCasimir : casimir F 4 ope.iP b hn ∈
      C48VacuumWard.descendantLevel F ω F.vacuum 4)
    (tracePair : ∀ x y : P,
      LinearMap.trace ℂ P ((ope.primaryAction x).comp (ope.primaryAction y)) =
        (-104725 / 4 : ℂ) * s y x)
    {t : BilinForm ℂ R} (modePairings : ModePairings ope t) (ward : WardContractions B D hn t)
    (projector : evenGramMatrix form ope b * evenGramMatrix form ope b =
      (1593 : ℂ) • evenGramMatrix form ope b) (i j : ι) :
    (∑ a, ∑ c, ∑ d, harmonicQuartic form ope b i a c d *
      harmonicQuartic form ope b j a c d) =
      (174636999688671875 / 85975042 : ℂ) * (1 : Mat) i j := by
  let A (c : ι) := LinearMap.toMatrix b b (ope.primaryAction (b c))
  let φ := harmonicQuartic form ope b
  let u := h48 - 75 / 2096
  have dual : ⇑(s.dualBasis hn b) = b :=
    (BilinForm.dualBasis_eq_iff hn b b).mpr fun i j => by
      rw [orth, one_entry_swap j i, Matrix.one_apply]
  have coord (x : P) (a : ι) : b.repr x a = s x (b a) := by
    have h := BilinForm.dualBasis_repr_apply hn (s.dualBasis hn b) x a
    rw [BilinForm.dualBasis_dualBasis hn symm, dual] at h
    exact h
  have paired (x y : P) : (∑ c, s x (b c) * s y (b c)) = s x y := by
    calc
      _ = ∑ c, b.repr x c • s (b c) y := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [coord, symm.eq y (b c), smul_eq_mul]
      _ = s (∑ c, b.repr x c • b c) y := by
        simp only [BilinForm.sum_left, s.map_smul₂]
      _ = _ := by rw [b.sum_repr]
  have entry (c i j : ι) : A c i j = s (B (wedge (b c) (b j))) (b i) := by
    dsimp only [A]
    rw [LinearMap.toMatrix_apply, coord, ope.primaryAction_apply]
  have adj2 (a : P) (v w : V) :
      form (μ 2 (ope.iP a) v) w = -form v (μ 2 (ope.iP a) w) := by
    simpa only [show (4 : ℤ) - 2 = 2 by decide] using adjP a 2 v w
  have actionSkew (a x y : P) :
      s (B (wedge a x)) y = -s (B (wedge a y)) x := by
    rw [← ope.primaryAction_apply, ← ope.primaryAction_apply]
    change s (ope.π (μ 2 (ope.iP a) (ope.iP x))) y =
      -s (ope.π (μ 2 (ope.iP a) (ope.iP y))) x
    rw [projection, projection, adj2, grades.symmetric.eq (ope.iP x)]
  have skew (c : ι) : (A c)ᵀ = -A c := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.neg_apply, entry]
    exact actionSkew _ _ _
  have cyclic (a x y : P) : s (B (wedge a x)) y = s (B (wedge x y)) a := by
    rw [LocalOPE.wedge_swap x a, map_neg, s.map_neg₂, actionSkew x a y, neg_neg]
  have crossed (c i j : ι) : A c i j = -s (B (wedge (b i) (b j))) (b c) := by
    rw [entry, cyclic (b c), LocalOPE.wedge_swap (b i) (b j), map_neg, s.map_neg₂]
  have trWard (c d : ι) : (A c * A d).trace = (-2 * (104725 / 8 : ℂ)) * (1 : Mat) c d := by
    have t := tracePair (b c) (b d)
    rw [LinearMap.trace_eq_matrix_trace ℂ b, LinearMap.toMatrix_comp b b b,
      symm.eq (b d) (b c), orth] at t
    norm_num at t ⊢
    exact t
  have fully := evenGramResidual_symmetric ope vir grades gradeOne primaryRange pairing projection
    conformal translate virAdj highestQ adjP evenSymm
  have first (i j k l : ι) : φ j i k l = φ i j k l := by
    have t := fully (![b i, b j, b k, b l]) (Equiv.swap 0 1)
    simp [Equiv.swap_apply_def] at t
    simp only [φ, harmonicQuartic, t, radial]
    rw [one_entry_swap i j]
    ring
  have middle (i j k l : ι) : φ i k j l = φ i j k l := by
    have t := fully (![b i, b j, b k, b l]) (Equiv.swap 1 2)
    simp [Equiv.swap_apply_def] at t
    simp only [φ, harmonicQuartic, t, radial]
    rw [one_entry_swap j k]
    ring
  have last (i j k l : ι) : φ i j l k = φ i j k l := by
    have t := fully (![b i, b j, b k, b l]) (Equiv.swap 2 3)
    simp [Equiv.swap_apply_def] at t
    simp only [φ, harmonicQuartic, t, radial]
    rw [one_entry_swap k l]
    ring
  have pair (i j k l : ι) : φ k l i j = φ i j k l := by
    rw [← middle k l i j, first i k l j, last i k j l, middle i j k l]
  have across (b d j a : ι) : φ b d j a = φ b a j d := by
    rw [← middle b d j a, last b j a d, middle b a j d]
  have traceFree (i j : ι) : (∑ a, φ i j a a) = 0 := by
    have t := evenGramResidual_pair_trace ope b hn symm conformal translate virAdj highestQ
      projection grades.symmetric adj2 vacuumCasimir tracePair (b i) (b j)
    rw [dual, orth] at t
    simp only [φ, harmonicQuartic, Finset.sum_sub_distrib, ← Finset.mul_sum, radial_trace]
    have swap (a : ι) : evenGramResidual form ope (b i) (b j) (b a) (b a) =
        evenGramResidual form ope (b a) (b a) (b i) (b j) := by
      let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
      have h0 : σ 0 = 2 := by decide
      have h1 : σ 1 = 3 := by decide
      have h2 : σ 2 = 0 := by decide
      have h3 : σ 3 = 1 := by decide
      simpa [h0, h1, h2, h3] using fully (![b a, b a, b i, b j]) σ
    rw [Finset.sum_congr rfl (fun a _ => swap a), t, dim]
    norm_num
    ring
  have gram : evenGramMatrix form ope b =
      bracketGram A + quarticMatrix φ + (2 * h48) • symProj + u • metricTensor := by
    have rad := congrArg (h48 • ·) (radial_matrix (ι := ι))
    simp only [smul_add, smul_smul] at rad
    rw [mul_comm h48 2] at rad
    have rearrange : (2 * h48) • symProj + u • metricTensor =
        h48 • quarticMatrix (radial (ι := ι)) - (75 / 2096 : ℂ) • metricTensor := by
      rw [rad]
      dsimp only [u]
      module
    rw [add_assoc (bracketGram A + quarticMatrix φ), rearrange]
    ext ⟨i, j⟩ ⟨k, l⟩
    simp only [evenGramMatrix, quarticMatrix, Matrix.of_apply, Matrix.add_apply,
      bracketGram_entry, crossed, neg_mul_neg, paired, φ, harmonicQuartic, evenGramResidual,
      metricTensor, vecMulVec_apply, omega, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, orth]
    ring
  have scalar : 2 * (104725 / 8 : ℂ) + 2 * h48 + n * u = 0 := by
    norm_num [u, dim]
  obtain ⟨sqWard, sandwich⟩ := primaryAction_contractions ope b hn symm coord modePairings ward
  have h := ptr_quartic_sq A φ (evenGramMatrix form ope b) (104725 / 8) (48175 / 4)
    1593 h48 u skew sqWard trWard sandwich first pair across traceFree
    gram scalar projector
  have hentry := congrFun (congrFun h i) j
  change (∑ a, ∑ p : ι × ι, φ i a p.1 p.2 * φ p.1 p.2 j a) = _ at hentry
  simp only [Fintype.sum_prod_type, Matrix.smul_apply, smul_eq_mul] at hentry
  norm_num [u, dim] at hentry
  rw [← hentry]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun d _ => ?_
  change φ i a c d * φ j a c d = φ i a c d * φ c d j a
  rw [pair j a c d]

open UpperHalfPlane
open C48VacuumWard (weight words word vacuumWord)
open scoped MatrixGroups

set_option maxHeartbeats 800000 in
-- Applying the Ward trace theorem elaborates the dependent grade restrictions.
/-- The harmonic covariance follows from the ordinary Ward trace design at
weights five through eight, together with the mixed-channel Ward identities. -/
theorem harmonicQuartic_covariance_of_ward [FiniteDimensional ℂ P]
    (ope : LocalOPE (Q := Q) F s B D)
    (b : Module.Basis ι ℂ P) (hn : s.Nondegenerate) (symm : s.IsSymm)
    (orth : ∀ i j, s (b i) (b j) = (1 : Mat) i j) (dim : Fintype.card ι = 42987519)
    (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form) (gradeOne : G.grade 1 = ⊥)
    (primaryRange : LinearMap.range ope.iP = (primary G ω form).map (G.grade 3).subtype)
    (pairing : ∀ a b, form (ope.iP a) (ope.iP b) = s a b)
    (projection : ∀ v a, s (ope.π v) a = form v (ope.iP a))
    (conformal : ope.conformal = ω) (translate : F.translation = μ 0 ω)
    (virAdj : ∀ (m : ℤ) (v w : V), form (μ (1 - m) ω v) w = form v (μ (m + 1) ω w))
    (highestQ : ∀ c m, 0 < m → μ (m + 1) ω (ope.iQ c) = 0)
    (adjP : ∀ (a : P) (m : ℤ) (v w : V),
      form (μ m (ope.iP a) v) w = -form v (μ (4 - m) (ope.iP a) w))
    (evenSymm : ∀ a b, ope.C a b = ope.C b a)
    (vacuumCasimir : casimir F 4 ope.iP b hn ∈
      C48VacuumWard.descendantLevel F ω F.vacuum 4)
    (tracePair : ∀ x y : P,
      LinearMap.trace ℂ P ((ope.primaryAction x).comp (ope.primaryAction y)) =
        (-104725 / 4 : ℂ) * s y x)
    {t : BilinForm ℂ R} (modePairings : ModePairings ope t) (ward : WardContractions B D hn t)
    (gradeFour : ∀ c, ope.iQ c ∈ G.grade 4)
    (weightFour : ∀ c, μ 1 ω (ope.iQ c) = (4 : ℂ) • ope.iQ c)
    (evenAdj : ∀ (c : Q) (m : ℤ) (v w : V),
      form (μ m (ope.iQ c) v) w = form v (μ (2 * 4 - 2 - m) (ope.iQ c) w))
    (f : ModularForm 𝒮ℒ 24)
    (character : qExpansion 1 f =
      (qExpansion 1 ModularForm.discriminant).divXPowOrder ^ 2 * C48Character.gradeSeries G)
    (π : V →ₗ[ℂ] V) (fix : π F.vacuum = F.vacuum)
    (map_grade : ∀ {d : ℤ} {v : V}, v ∈ G.grade d → π v ∈ G.grade d)
    (intertwine : ∀ m > (0 : ℤ), ∀ v, μ (m + 1) ω (π v) = π (μ (m + 1) ω v))
    (traceDesign : ∀ (block : Fin 7), 1 ≤ block.val ∧ block.val ≤ 4 →
      ∀ {v : V} (hv : v ∈ G.grade (weight block)),
        LinearMap.trace ℂ (G.grade 3) (G.modeBlock hv 3 3) =
          LinearMap.trace ℂ (G.grade 3) (G.modeBlock (map_grade hv) 3 3))
    (project : ∀ (block : Fin 7), 1 ≤ block.val ∧ block.val ≤ 4 →
      ∀ {v : V}, v ∈ G.grade (weight block) →
        ∃ α : Fin (words block).length → ℂ,
          π v = ∑ q, α q • vacuumWord F ω (word block q))
    (i j : ι) :
    (∑ a, ∑ c, ∑ d, harmonicQuartic form ope b i a c d *
      harmonicQuartic form ope b j a c d) =
      (174636999688671875 / 85975042 : ℂ) * (1 : Mat) i j := by
  have injective : Function.Injective ope.iP :=
    (show Function.LeftInverse ope.π ope.iP from ope.project_primary).injective
  obtain ⟨e, coords⟩ := splitOfRange vir grades ope.iP injective primaryRange
  have highestP (a : P) (m : ℤ) (hm : 0 < m) : μ (m + 1) ω (ope.iP a) = 0 := by
    obtain ⟨x, hx, hval⟩ := Submodule.mem_map.mp
      (primaryRange ▸ LinearMap.mem_range_self ope.iP a)
    rw [← hval]
    exact (mem_primary_iff vir grades gradeOne x).mp hx m hm
  have weightThree (a : P) : μ 1 ω (ope.iP a) = (3 : ℂ) • ope.iP a :=
    conformal ▸ ope.conformal_weight a
  have traceEven (c d : Q) :
      LinearMap.trace ℂ P ((compressedMode G e (gradeFour c)).comp
        (compressedMode G e (gradeFour d))) = 1593 * form (ope.iQ c) (ope.iQ d) :=
    trace_compressed_weightFour_pair G (gradeFour c) (gradeFour d) gradeOne grades
      ope.iP e coords f character vir translate ope.translation_mode highestP weightThree virAdj
      (weightFour c) (weightFour d) (highestQ c) (highestQ d) (evenAdj c) (evenAdj d 3)
      π fix map_grade intertwine traceDesign project
  have projector := evenGramMatrix_sq_of_mode_trace ope b orth grades e coords projection
    conformal translate virAdj highestP highestQ adjP evenSymm gradeFour traceEven
  exact harmonicQuartic_covariance ope b hn symm orth dim vir grades gradeOne primaryRange
    pairing projection conformal translate virAdj highestQ adjP evenSymm vacuumCasimir
    tracePair modePairings ward projector i j

#print axioms evenGramMatrix_sq_of_mode_trace
#print axioms harmonicQuartic_covariance
#print axioms harmonicQuartic_covariance_of_ward

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for name in [``evenGramMatrix_sq_of_mode_trace, ``harmonicQuartic_covariance,
      ``harmonicQuartic_covariance_of_ward] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all allowed.contains do
      throwError "Unexpected axiom closure for {name}: {axioms}"

end VOA

end

end D5.S3.VertexAlgebra.StateField.C48HarmonicQuartic
