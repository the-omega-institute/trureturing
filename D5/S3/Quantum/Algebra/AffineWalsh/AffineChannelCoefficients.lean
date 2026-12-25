/- GID: D5/S3/Quantum/Algebra/AffineWalsh/AffineChannelCoefficients
   generality: I
   mirror-B: D5/B/S3/Quantum/Algebra/AffineWalsh/AffineChannelCoefficients
   mirror-E: none(waiver:matrix-transformations)
   anchors: []
   utility: none
   digest: The integral affine coefficient image has constant column sums, and an affine involution gives a trace-preserving orthogonal rational projector pair; constant maps fail trace preservation. -/

import D5.S3.Quantum.Algebra.AffineWalsh.FiniteAffine
import D5.S3.Quantum.Algebra.AffineWalsh.IntegralKraus
import D5.S3.Quantum.Algebra.AffineWalsh.ImageDimension
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Module

namespace D5.S3.Quantum.Algebra.AffineWalsh

open Matrix FiniteAffine

/-- The same forward action, with integral rather than rational matrix entries. -/
def integralForwardAffine (f : Affine) : Matrix Cell Cell ℤ :=
  fun y x => if y = eval f x then 1 else 0

private theorem integralForwardAffine_colSum (f : Affine) (x : Cell) :
    ∑ y, integralForwardAffine f y x = 1 := by
  simp [integralForwardAffine]

/-- The common column sum of an integral affine coefficient image is the total coefficient. -/
theorem affineIntegral_sum_column (coeff : Affine → ℤ) (x : Cell) :
    (∑ y, (∑ f, coeff f • integralForwardAffine f) y x) = ∑ f, coeff f := by
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  congr 1
  funext f
  rw [← Finset.mul_sum, integralForwardAffine_colSum, mul_one]

/-- Trace preservation forces the integral affine images into one signed permutation. -/
theorem affineIntegral_tracePreserving {I : Type*} [Fintype I] (coeff : I → Affine → ℤ)
    (K : I → Matrix Cell Cell ℤ)
    (hK : ∀ j, K j = ∑ f, coeff j f • integralForwardAffine f)
    (h : ∑ j, (K j)ᵀ * K j = 1) :
    ∃ (j : I) (σ : Equiv.Perm Cell) (sign : ℤ), (sign = 1 ∨ sign = -1) ∧
      (∀ y x, K j y x = if y = σ x then sign else 0) ∧
      (∀ k, k ≠ j → K k = 0) := by
  classical
  apply IntegralKraus.integral_kraus_permutation K h
  exact ⟨fun j => ∑ f, coeff j f, fun j x => by rw [hK]; exact affineIntegral_sum_column (coeff j) x⟩


private theorem transpose_forwardAffine_of_involution (f : Affine)
    (hf : comp f f = identity) : (forwardAffine f.scale f.shift)ᵀ = forwardAffine f.scale f.shift := by
  funext y x
  change (if x = eval f y then (1 : ℚ) else 0) = if y = eval f x then 1 else 0
  obtain hff := congrArg (fun g : Affine => eval g x) hf
  rw [eval_comp, eval_identity] at hff
  obtain hgg := congrArg (fun g : Affine => eval g y) hf
  rw [eval_comp, eval_identity] at hgg
  have h : (x = eval f y) ↔ (y = eval f x) := by
    constructor
    · intro h
      rw [h, hgg]
    · intro h
      rw [h, hff]
  simp only [h]

private theorem projectors_preserve_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℚ) (hP : P * P = 1) (hT : Pᵀ = P) :
    let plus : Matrix ι ι ℚ := (1/2 : ℚ) • (1 + P)
    let minus : Matrix ι ι ℚ := (1/2 : ℚ) • (1 - P)
    plusᵀ * plus + minusᵀ * minus = 1 := by
  simp only [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_sub,
    Matrix.transpose_one, hT, smul_mul_smul_comm, ← smul_add]
  have hExp : (1 + P) * (1 + P) + (1 - P) * (1 - P) = 1 + 1 + (P * P + P * P) := by
    noncomm_ring
  rw [hExp, hP]
  module

/-- The two half-sums with an affine involution give a rational trace-preserving pair. -/
theorem affine_involution_projector_pair (f : Affine) (hf : comp f f = identity) :
    let P := forwardAffine f.scale f.shift
    let plus : CellMatrix := (1/2 : ℚ) • (1 + P)
    let minus : CellMatrix := (1/2 : ℚ) • (1 - P)
    plusᵀ * plus + minusᵀ * minus = 1 := by
  apply projectors_preserve_trace
  · rw [forwardAffine_mul, hf, forwardAffine_identity]
  · exact transpose_forwardAffine_of_involution f hf

/-- The forward matrix of a constant map has an all-ones Gram matrix. -/
private theorem constant_affine_gram (a : Cell) :
    let f := constant a
    let M := forwardAffine f.scale f.shift
    Mᵀ * M = (of fun _ _ => 1 : CellMatrix) := by
  intro f M
  ext x y
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  change (∑ z : Cell, (if z = eval (constant a) x then (1 : ℚ) else 0) *
    (if z = eval (constant a) y then 1 else 0)) = 1
  have hConstant (b : Cell) : eval (constant a) b = a :=
    congrArg Affine.shift ((comp_constant (constant a) b).symm.trans
      ((left_zero_iff (constant a)).mpr ⟨a, rfl⟩ (constant b)))
  simp only [hConstant]
  simp [mul_ite]

theorem constant_affine_not_trace_preserving (a : Cell) :
    let M := forwardAffine (constant a).scale (constant a).shift
    Mᵀ * M ≠ 1 := by
  intro M h
  have hm := (constant_affine_gram a).symm.trans h
  have hx := congrArg (fun N : CellMatrix => N (0, 0, 0) (1, 0, 0)) hm
  simp at hx

/-- The two affine half-sums are orthogonal idempotents in the rational representation. -/
theorem affine_involution_projectors_in_image (f : Affine) (hf : comp f f = identity) :
    let P := forwardAffine f.scale f.shift
    let plus : CellMatrix := (1/2 : ℚ) • (1 + P)
    let minus : CellMatrix := (1/2 : ℚ) • (1 - P)
    plus ∈ (affineMonoidAlgebraHom ℚ).range ∧ minus ∈ (affineMonoidAlgebraHom ℚ).range ∧
      plus * plus = plus ∧ minus * minus = minus ∧ plus * minus = 0 ∧ minus * plus = 0 := by
  intro P plus minus
  have hPP : P * P = 1 := by
    rw [show P = forwardAffine f.scale f.shift from rfl, forwardAffine_mul, hf,
      forwardAffine_identity]
  let S := (affineMonoidAlgebraHom ℚ).range
  have hP : P ∈ S := by
    change P ∈ (affineMonoidAlgebraHom ℚ).range
    rw [affineMonoidAlgebraHom_algebraRange]
    apply Algebra.subset_adjoin
    refine ⟨P, ⟨(f.scale, f.shift), rfl⟩, ?_⟩
    ext x y
    rfl
  refine ⟨S.smul_mem (S.add_mem S.one_mem hP) _, S.smul_mem (S.sub_mem S.one_mem hP) _,
    ?_, ?_, ?_, ?_⟩
  · change ((1/2 : ℚ) • (1 + P)) * ((1/2 : ℚ) • (1 + P)) = _
    rw [smul_mul_smul_comm, show (1 + P) * (1 + P) = 1 + P + P + P * P by noncomm_ring, hPP]
    dsimp [plus]
    module
  · change ((1/2 : ℚ) • (1 - P)) * ((1/2 : ℚ) • (1 - P)) = _
    rw [smul_mul_smul_comm, show (1 - P) * (1 - P) = 1 - P - P + P * P by noncomm_ring, hPP]
    dsimp [minus]
    module
  · change ((1/2 : ℚ) • (1 + P)) * ((1/2 : ℚ) • (1 - P)) = _
    rw [smul_mul_smul_comm, show (1 + P) * (1 - P) = 1 - P * P by noncomm_ring,
      hPP, sub_self, smul_zero]
  · change ((1/2 : ℚ) • (1 - P)) * ((1/2 : ℚ) • (1 + P)) = _
    rw [smul_mul_smul_comm, show (1 - P) * (1 + P) = 1 - P * P by noncomm_ring,
      hPP, sub_self, smul_zero]

end D5.S3.Quantum.Algebra.AffineWalsh
