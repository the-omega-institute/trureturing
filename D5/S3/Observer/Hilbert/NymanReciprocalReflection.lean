/- GID: D5/S3/Observer/Hilbert/NymanReciprocalReflection
   generality: G
   mirror-B: D5/B/S3/Observer/Hilbert/NymanReciprocalReflection
   mirror-E: none(waiver:universal-hilbert-construction)
   anchors: []
   utility: none
   digest: Reciprocal reflection preserves the actual half-line Nyman Gram and finite synthesis. -/

import D5.S3.Observer.Hilbert.NymanHalflineMellinKernel
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Reciprocal Gram reflection and finite Nyman range isometries -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Observer.Hilbert.NymanReciprocalReflection

open Set MeasureTheory
open scoped InnerProductSpace BigOperators
open D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance (Carrier)
open D5.S3.Observer.Hilbert.NymanHalflineMellinKernel
open D5.S3.Constants.InnerProducts.FractionalReciprocalInnerProduct (positiveMeasure)

private theorem source_inner (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    inner ℂ (realSourceVector a ha) (realSourceVector b hb) =
      ∫ x in Ioi (0 : ℝ),
        ((Int.fract (1 / (a * x)) : ℝ) : ℂ) *
        ((Int.fract (1 / (b * x)) : ℝ) : ℂ) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [realSourceVector_coe_ae a ha, realSourceVector_coe_ae b hb]
    with x hx hy
  simp only [hx, hy, RCLike.inner_apply', Complex.conj_ofReal]

private theorem reciprocal_inner (L a b : ℝ) (hL : 0 < L)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (haL : a ≤ L) (hbL : b ≤ L) :
    inner ℂ (realSourceVector (L / a) ((one_le_div (by linarith)).2 haL))
      (realSourceVector (L / b) ((one_le_div (by linarith)).2 hbL)) =
      (a * b / L) • inner ℂ (realSourceVector a ha) (realSourceVector b hb) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  let g : ℝ → ℂ := fun x =>
    ((Int.fract (1 / ((L / a) * x)) : ℝ) : ℂ) *
      ((Int.fract (1 / ((L / b) * x)) : ℝ) : ℂ)
  have hs := integral_comp_mul_left_Ioi' g 0 (div_pos (mul_pos ha0 hb0) hL)
  simp only [mul_zero] at hs
  have heq : (fun x => g ((a * b / L) * x)) = fun x =>
      ((Int.fract (1 / (a * x)) : ℝ) : ℂ) *
        ((Int.fract (1 / (b * x)) : ℝ) : ℂ) := by
    funext x
    have h₁ : (L / a) * ((a * b / L) * x) = b * x := by
      field_simp [ha0.ne', hb0.ne', hL.ne']
    have h₂ : (L / b) * ((a * b / L) * x) = a * x := by
      field_simp [ha0.ne', hb0.ne', hL.ne']
    dsimp only [g]
    rw [h₁, h₂, mul_comm]
  rw [heq] at hs
  simpa only [source_inner, g] using hs.symm

/-- The reflected column, including the weight forced by Lebesgue scaling. -/
def reflectedVector (L a : ℝ) (ha : 1 ≤ a) (haL : a ≤ L) : Carrier :=
  (((Real.sqrt L / a : ℝ) : ℂ)) •
    realSourceVector (L / a) ((one_le_div (by linarith)).2 haL)

/-- Weighted reciprocal reflection preserves the literal half-line Gram pairing. -/
theorem reciprocal_gram (L a b : ℝ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (haL : a ≤ L) (hbL : b ≤ L) :
    inner ℂ (reflectedVector L a ha haL) (reflectedVector L b hb hbL) =
      inner ℂ (realSourceVector a ha) (realSourceVector b hb) := by
  have hL : 0 < L := by linarith
  have ha0 : a ≠ 0 := by linarith
  have hb0 : b ≠ 0 := by linarith
  have hw : (Real.sqrt L / a) * (Real.sqrt L / b) * (a * b / L) = 1 := by
    calc
      _ = (Real.sqrt L * Real.sqrt L) / L := by
        field_simp [ha0, hb0, hL.ne']
        <;> ring
      _ = 1 := by rw [Real.mul_self_sqrt hL.le, div_self hL.ne']
  simp only [reflectedVector, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, reciprocal_inner L a b hL ha hb haL hbL]
  rw [Complex.real_smul]
  calc
    _ = (((Real.sqrt L / a) * (Real.sqrt L / b) * (a * b / L) : ℝ) : ℂ) *
        inner ℂ (realSourceVector a ha) (realSourceVector b hb) := by
      simp only [Complex.ofReal_mul]
      ring
    _ = _ := by rw [hw, Complex.ofReal_one, one_mul]

/-- Synthesis of an arbitrary finite family of actual Nyman columns. -/
def sourceMap (N : ℕ) (a : Fin N → ℝ) (ha : ∀ i, 1 ≤ a i) :
    EuclideanSpace ℂ (Fin N) →ₗ[ℂ] Carrier :=
  (EuclideanSpace.basisFun (Fin N) ℂ).toBasis.constr ℂ
    (fun i => realSourceVector (a i) (ha i))

/-- Synthesis after weighted reciprocal reflection of every parameter. -/
def reflectedMap (N : ℕ) (L : ℝ) (a : Fin N → ℝ) (ha : ∀ i, 1 ≤ a i)
    (haL : ∀ i, a i ≤ L) : EuclideanSpace ℂ (Fin N) →ₗ[ℂ] Carrier :=
  (EuclideanSpace.basisFun (Fin N) ℂ).toBasis.constr ℂ
    (fun i => reflectedVector L (a i) (ha i) (haL i))

private theorem sourceMap_apply (N : ℕ) (a : Fin N → ℝ) (ha : ∀ i, 1 ≤ a i)
    (c : EuclideanSpace ℂ (Fin N)) :
    sourceMap N a ha c = ∑ i, c i • realSourceVector (a i) (ha i) := by
  simp [sourceMap, Module.Basis.constr_apply_fintype, EuclideanSpace.basisFun_repr]

private theorem reflectedMap_apply (N : ℕ) (L : ℝ) (a : Fin N → ℝ)
    (ha : ∀ i, 1 ≤ a i) (haL : ∀ i, a i ≤ L) (c : EuclideanSpace ℂ (Fin N)) :
    reflectedMap N L a ha haL c = ∑ i, c i • reflectedVector L (a i) (ha i) (haL i) := by
  simp [reflectedMap, Module.Basis.constr_apply_fintype, EuclideanSpace.basisFun_repr]

private theorem synthesis_norm (N : ℕ) (L : ℝ) (a : Fin N → ℝ)
    (ha : ∀ i, 1 ≤ a i) (haL : ∀ i, a i ≤ L) (c : EuclideanSpace ℂ (Fin N)) :
    ‖reflectedMap N L a ha haL c‖ = ‖sourceMap N a ha c‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [norm_sq_eq_re_inner (𝕜 := ℂ)]
  congr 1
  simp only [sourceMap_apply, reflectedMap_apply, sum_inner, inner_sum,
    inner_smul_left, inner_smul_right, reciprocal_gram L]

/-- Reflection descends through all coefficient relations to an isometry of the actual spans.
Repeated parameters and the empty family require no separate independence assumption. -/
theorem finite_reciprocal_isometry (N : ℕ) (L : ℝ) (a : Fin N → ℝ)
    (ha : ∀ i, 1 ≤ a i) (haL : ∀ i, a i ≤ L) :
    ∃ U : (sourceMap N a ha).range ≃ₗᵢ[ℂ] (reflectedMap N L a ha haL).range,
      ∀ c : EuclideanSpace ℂ (Fin N),
        (U ⟨sourceMap N a ha c, ⟨c, rfl⟩⟩ : Carrier) = reflectedMap N L a ha haL c := by
  let B := sourceMap N a ha
  let D := reflectedMap N L a ha haL
  have hn (c) : ‖D c‖ = ‖B c‖ := synthesis_norm N L a ha haL c
  have hk : B.ker = D.ker := by
    ext c
    change B c = 0 ↔ D c = 0
    constructor
    · intro hc
      apply norm_eq_zero.mp
      rw [hn, hc, norm_zero]
    · intro hc
      apply norm_eq_zero.mp
      rw [← hn, hc, norm_zero]
  let e : B.range ≃ₗ[ℂ] D.range :=
    (B.quotKerEquivRange.symm.trans (Submodule.quotEquivOfEq _ _ hk)).trans
      D.quotKerEquivRange
  have he (c : EuclideanSpace ℂ (Fin N)) :
      (e ⟨B c, ⟨c, rfl⟩⟩ : Carrier) = D c := by
    have hp : B.quotKerEquivRange.symm ⟨B c, ⟨c, rfl⟩⟩ = B.ker.mkQ c :=
      LinearMap.quotKerEquivRange_symm_apply_image B c ⟨c, rfl⟩
    have hq : (Submodule.quotEquivOfEq B.ker D.ker hk) (B.ker.mkQ c) = D.ker.mkQ c :=
      Submodule.quotEquivOfEq_mk B.ker D.ker hk c
    calc
      _ = (D.quotKerEquivRange
          ((Submodule.quotEquivOfEq B.ker D.ker hk) (B.ker.mkQ c)) : Carrier) :=
        congrArg (fun z => (D.quotKerEquivRange
          ((Submodule.quotEquivOfEq B.ker D.ker hk) z) : Carrier)) hp
      _ = (D.quotKerEquivRange (D.ker.mkQ c) : Carrier) :=
        congrArg (fun z => (D.quotKerEquivRange z : Carrier)) hq
      _ = D c := LinearMap.quotKerEquivRange_apply_mk D c
  let U : B.range ≃ₗᵢ[ℂ] D.range :=
    { toLinearEquiv := e
      norm_map' := by
        rintro ⟨y, c, rfl⟩
        change ‖(e ⟨B c, _⟩ : Carrier)‖ = ‖B c‖
        rw [he, hn] }
  exact ⟨U, he⟩

/-- Keeping any target fixed adds the exact correlation defect to the error.
The Gram isometry alone does not identify target approximation errors. -/
theorem fixed_target_error (N : ℕ) (L : ℝ) (a : Fin N → ℝ)
    (ha : ∀ i, 1 ≤ a i) (haL : ∀ i, a i ≤ L) (h : Carrier)
    (c : EuclideanSpace ℂ (Fin N)) :
    ‖h - reflectedMap N L a ha haL c‖ ^ 2 =
      ‖h - sourceMap N a ha c‖ ^ 2 +
        2 * Complex.re (inner ℂ h
          (sourceMap N a ha c - reflectedMap N L a ha haL c)) := by
  rw [norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ),
    synthesis_norm N L a ha haL, inner_sub_right, Complex.sub_re]
  simp only [RCLike.re_to_complex]
  ring

#print axioms reciprocal_gram
#print axioms finite_reciprocal_isometry
#print axioms fixed_target_error

end D5.S3.Observer.Hilbert.NymanReciprocalReflection
