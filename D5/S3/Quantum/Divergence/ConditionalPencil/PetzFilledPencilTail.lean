/- GID: D5/S3/Quantum/Divergence/ConditionalPencil/PetzFilledPencilTail
   generality: G
   mirror-B: D5/B/S3/Quantum/Divergence/ConditionalPencil/PetzFilledPencilTail
   mirror-E: none(waiver:finite-matrix-proof)
   anchors: []
   utility: none
   digest: Support cancellation controls the physical square by an integrable cubic tail. -/

import D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilRemainder
import D5.S3.Quantum.Divergence.ConditionalHockeyStickOrthogonalReduction
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Module

/-!
The filled-pencil residual has an exact cancellation on the right support.
Loewner floors on the interior path give a uniform cubic bound for the
square coefficient and absolute integrability on the positive axis.
-/

set_option autoImplicit false

noncomputable section

open Matrix MeasureTheory Set
open scoped ComplexOrder Kronecker MatrixOrder
open PetzFilledConditionalResolvent
  (filledRight kernelProjection kernelProjection_idempotent
    kernelProjection_isHermitian kernelProjection_mulVec_eq_self_iff
    pencil pencil_mulVec pencil_posDef)
open D5.S3.Quantum.Information.PartialTraceMutualInformation
  (partialTraceRight partialTraceRight_add partialTraceRight_posSemidef)
open D5.S3.Quantum.Divergence.ConditionalHockeyStickOrthogonalReduction
  (partialTraceRight_smul)

namespace PetzFilledPencilTail

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A matrix annihilating the kernel of a Hermitian matrix annihilates its kernel projection. -/
theorem mul_kernelProjection_eq_zero {X M : Matrix n n ℂ}
    (hX : X.IsHermitian) (hker : ∀ z : n → ℂ, X *ᵥ z = 0 → M *ᵥ z = 0) :
    M * kernelProjection hX = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro z
  rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  apply hker
  apply (kernelProjection_mulVec_eq_self_iff hX _).mp
  rw [Matrix.mulVec_mulVec, kernelProjection_idempotent]

private theorem supportProjection_mul {X M : Matrix n n ℂ}
    (hX : X.IsHermitian) (hM : M.IsHermitian)
    (hker : ∀ z : n → ℂ, X *ᵥ z = 0 → M *ᵥ z = 0) :
    (1 - kernelProjection hX) * M = M := by
  have hleft : kernelProjection hX * M = 0 := by
    simpa only [Matrix.conjTranspose_mul, hM.eq, (kernelProjection_isHermitian hX).eq,
      Matrix.conjTranspose_zero] using
      congrArg (fun A : Matrix n n ℂ => Aᴴ) (mul_kernelProjection_eq_zero hX hker)
  rw [sub_mul, one_mul, hleft, sub_zero]

/-- The residual in the verified square expansion, in column vector coordinates. -/
def residual {X : Matrix n n ℂ} (hX : X.IsHermitian)
    (Y G Z : Matrix n n ℂ) (v : ℝ) : n × n → ℂ :=
  G.vec - pencil Z G v *ᵥ ((pencil Y (filledRight hX) v)⁻¹ *ᵥ X.vec)

/-- The coefficient of `t ^ 2` in
`PetzFilledPencilRemainder.shiftedIntegrand_sub_eq_square`.
`residual_eq_vec` identifies its vector with the `B.vec` of that theorem. -/
def squareIntegrand {X : Matrix n n ℂ} (hX : X.IsHermitian)
    (Y G Z : Matrix n n ℂ) (t v : ℝ) : ℝ :=
  RHLinalg.hermForm
    (pencil (Y + (t : ℂ) • Z) (X + (t : ℂ) • G + kernelProjection hX) v)⁻¹
    (residual hX Y G Z v)

theorem residual_eq_vec {X : Matrix n n ℂ} (hX : X.IsHermitian)
    (Y G Z : Matrix n n ℂ) (v : ℝ) :
    let y := (pencil Y (filledRight hX) v)⁻¹ *ᵥ X.vec
    let W := Matrix.of (fun i j : n => y (j, i))
    residual hX Y G Z v = (G - (Z * W + (v : ℂ) • (W * G))).vec := by
  intro y W
  have hW : W.vec = y := by
    funext k
    rcases k with ⟨j, i⟩
    rfl
  change G.vec - pencil Z G v *ᵥ y = _
  rw [← hW, pencil_mulVec, Matrix.vec_sub]

/-- Multiplying the actual residual by v cancels its leading term. -/
theorem smul_residual {X Y G Z : Matrix n n ℂ}
    (hX : X.PosSemidef) (hY : Y.PosDef) (hG : G.IsHermitian)
    (hker : ∀ z : n → ℂ, X *ᵥ z = 0 → G *ᵥ z = 0)
    {v : ℝ} (hv : 0 ≤ v) :
    let Pi := 1 - kernelProjection hX.isHermitian
    let A := pencil Y (filledRight hX.isHermitian) v
    let C := pencil Z G v
    (v : ℂ) • residual hX.isHermitian Y G Z v =
      C *ᵥ (A⁻¹ *ᵥ (Y * Pi).vec) - (Z * Pi).vec := by
  intro Pi A C
  have hPiX : Pi * X = X := supportProjection_mul hX.isHermitian hX.isHermitian
    (fun _ hz => hz)
  have hPiE : Pi * kernelProjection hX.isHermitian = 0 := by
    change (1 - kernelProjection hX.isHermitian) * kernelProjection hX.isHermitian = 0
    rw [sub_mul, one_mul, kernelProjection_idempotent, sub_self]
  have hPiR : Pi * filledRight hX.isHermitian = X := by
    rw [filledRight, mul_add, hPiX, hPiE, add_zero]
  have hPiG : Pi * G = G := supportProjection_mul hX.isHermitian hG hker
  have hA : A *ᵥ Pi.vec = (Y * Pi).vec + (v : ℂ) • X.vec := by
    change pencil Y (filledRight hX.isHermitian) v *ᵥ Pi.vec = _
    rw [pencil_mulVec, hPiR, Matrix.vec_add, Matrix.vec_smul]
  have hC : C *ᵥ Pi.vec = (Z * Pi).vec + (v : ℂ) • G.vec := by
    change pencil Z G v *ᵥ Pi.vec = _
    rw [pencil_mulVec, hPiG, Matrix.vec_add, Matrix.vec_smul]
  have hdet : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (pencil_posDef hX hY hv).isUnit
  have hsolve : Pi.vec =
      A⁻¹ *ᵥ (Y * Pi).vec + (v : ℂ) • (A⁻¹ *ᵥ X.vec) := by
    calc
      Pi.vec = A⁻¹ *ᵥ (A *ᵥ Pi.vec) := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      _ = _ := by rw [hA, Matrix.mulVec_add, Matrix.mulVec_smul]
  have hcancel := hC.symm.trans (congrArg (fun w => C *ᵥ w) hsolve)
  rw [Matrix.mulVec_add, Matrix.mulVec_smul] at hcancel
  change (v : ℂ) • (G.vec - C *ᵥ (A⁻¹ *ᵥ X.vec)) = _
  rw [smul_sub, eq_sub_iff_add_eq]
  calc
    (v : ℂ) • G.vec - (v : ℂ) • (C *ᵥ (A⁻¹ *ᵥ X.vec)) + (Z * Pi).vec =
        ((Z * Pi).vec + (v : ℂ) • G.vec) -
          (v : ℂ) • (C *ᵥ (A⁻¹ *ᵥ X.vec)) := by abel
    _ = _ := by rw [hcancel, add_sub_cancel_right]

section Floors

private theorem kronecker_le_left {m : Type*} [Fintype m] [DecidableEq m]
    {U V : Matrix n n ℂ} (h : U ≤ V) :
    (1 : Matrix m m ℂ) ⊗ₖ U ≤ (1 : Matrix m m ℂ) ⊗ₖ V := by
  have hp := (Matrix.PosSemidef.one (n := m) (R := ℂ)).kronecker (Matrix.le_iff.mp h)
  have he : (1 : Matrix m m ℂ) ⊗ₖ (V - U) + (1 : Matrix m m ℂ) ⊗ₖ U =
      (1 : Matrix m m ℂ) ⊗ₖ V := by rw [← Matrix.kronecker_add, sub_add_cancel]
  rw [← he]
  exact le_add_of_nonneg_left hp.nonneg

private theorem pencil_floor {Y R : Matrix n n ℂ} {p s v : ℝ}
    (hY : p • (1 : Matrix n n ℂ) ≤ Y) (hR : s • (1 : Matrix n n ℂ) ≤ R)
    (hv : 0 ≤ v) :
    (p + v * s) • (1 : Matrix (n × n) (n × n) ℂ) ≤ pencil Y R v := by
  have hL : p • (1 : Matrix (n × n) (n × n) ℂ) ≤ (1 : Matrix n n ℂ) ⊗ₖ Y := by
    simpa only [Matrix.kronecker_smul, Matrix.one_kronecker_one] using
      (kronecker_le_left (m := n) hY)
  have hp := (Matrix.le_iff.mp hR).transpose.kronecker
    (Matrix.PosSemidef.one (n := n) (R := ℂ))
  have hscalar : s • (1 : Matrix (n × n) (n × n) ℂ) =
      (s • (1 : Matrix n n ℂ))ᵀ ⊗ₖ (1 : Matrix n n ℂ) := by
    rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_kronecker,
      Matrix.one_kronecker_one]
  have he : (R - s • (1 : Matrix n n ℂ))ᵀ ⊗ₖ (1 : Matrix n n ℂ) +
      s • (1 : Matrix (n × n) (n × n) ℂ) = Rᵀ ⊗ₖ (1 : Matrix n n ℂ) := by
    rw [hscalar, ← Matrix.add_kronecker, ← Matrix.transpose_add, sub_add_cancel]
  have hRight : s • (1 : Matrix (n × n) (n × n) ℂ) ≤ Rᵀ ⊗ₖ (1 : Matrix n n ℂ) := by
    rw [← he]
    exact le_add_of_nonneg_left hp.nonneg
  rw [pencil, Complex.coe_smul, add_smul, mul_smul v s]
  exact add_le_add hL (smul_le_smul_of_nonneg_left hRight hv)

private theorem affine_floor {M N : Matrix n n ℂ} {c δ t : ℝ}
    (hc : 0 ≤ c) (hM : c • (1 : Matrix n n ℂ) ≤ M) (hN : (M + N).PosSemidef)
    (ht : 0 ≤ t) (hδt : δ ≤ 1 - t) (hδ : 0 < δ) :
    (δ * c) • (1 : Matrix n n ℂ) ≤ M + (t : ℂ) • N := by
  calc
    (δ * c) • (1 : Matrix n n ℂ) ≤ ((1 - t) * c) • (1 : Matrix n n ℂ) :=
      smul_le_smul_of_nonneg_right (mul_le_mul_of_nonneg_right hδt hc)
        Matrix.PosSemidef.one.nonneg
    _ ≤ (1 - t) • M + t • (M + N) := by
      rw [mul_smul]
      exact (smul_le_smul_of_nonneg_left hM (hδ.le.trans hδt)).trans
        (le_add_of_nonneg_right (hN.smul ht).nonneg)
    _ = M + (t : ℂ) • N := by rw [Complex.coe_smul]; module

private theorem posDef_of_floor {M : Matrix n n ℂ} {c : ℝ}
    (hc : 0 < c) (hM : c • (1 : Matrix n n ℂ) ≤ M) : M.PosDef := by
  simpa only [sub_add_cancel] using
    Matrix.PosDef.posSemidef_add (Matrix.le_iff.mp hM)
      ((Matrix.PosDef.one : (1 : Matrix n n ℂ).PosDef).smul hc)

open scoped Matrix.Norms.L2Operator

-- The inverse-order argument from AudenaertBinaryHolevoBound.inverse_shift_norm_bound
-- applies on the original product index type.
attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace in
private theorem norm_inv_le_of_floor {M : Matrix n n ℂ} {c : ℝ}
    (hc : 0 < c) (hM : c • (1 : Matrix n n ℂ) ≤ M) : ‖M⁻¹‖ ≤ c⁻¹ := by
  have hP : M.PosDef := posDef_of_floor hc hM
  have hi := CStarAlgebra.ringInverse_le_ringInverse hM
    (IsStrictlyPositive.smul hc isStrictlyPositive_one)
  have hs : ((c • (1 : Matrix n n ℂ))⁻¹) = c⁻¹ • (1 : Matrix n n ℂ) := by
    letI : Invertible (c : ℂ) := invertibleOfNonzero (Complex.ofReal_ne_zero.mpr hc.ne')
    simpa only [invOf_eq_inv, ← Complex.ofReal_inv, Complex.coe_smul, inv_one] using
      (Matrix.inv_smul (A := (1 : Matrix n n ℂ)) (c : ℂ) (by simp))
  simp only [← Matrix.nonsing_inv_eq_ringInverse, hs] at hi
  apply (CStarAlgebra.norm_le_iff_le_algebraMap M⁻¹
    (inv_nonneg.mpr hc.le) hP.inv.posSemidef.nonneg).mpr
  simpa only [Algebra.algebraMap_eq_smul_one] using hi

end Floors

section Tail

open scoped Matrix.Norms.L2Operator

local notation "‖₂" w "‖" => ‖WithLp.toLp 2 w‖

private theorem norm_hermForm_le (M : Matrix n n ℂ) (w : n → ℂ) :
    ‖RHLinalg.hermForm M w‖ ≤ ‖M‖ * ‖₂w‖ ^ 2 := by
  have he : RHLinalg.hermForm M w =
      (inner ℂ (WithLp.toLp 2 w) (WithLp.toLp 2 (M *ᵥ w))).re := by
    simp only [RHLinalg.hermForm, RCLike.re_to_complex, EuclideanSpace.inner_toLp_toLp,
      dotProduct_comm (M *ᵥ w) (star w)]
  calc
    ‖RHLinalg.hermForm M w‖ ≤ ‖₂w‖ * ‖₂(M *ᵥ w)‖ := by
      rw [he, Real.norm_eq_abs]
      exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ ‖₂w‖ * (‖M‖ * ‖₂w‖) :=
      mul_le_mul_of_nonneg_left (M.l2_opNorm_mulVec (WithLp.toLp 2 w)) (norm_nonneg _)
    _ = _ := by ring

/-- A single bound for the residual for every v ≥ 1. -/
theorem norm_residual_le {X Y G Z : Matrix n n ℂ}
    (hX : X.PosSemidef) (hY : Y.PosDef) (hG : G.IsHermitian)
    (hker : ∀ z : n → ℂ, X *ᵥ z = 0 → G *ᵥ z = 0)
    {p s : ℝ} (hp : 0 < p) (hs : 0 < s)
    (hYL : p • (1 : Matrix n n ℂ) ≤ Y)
    (hXR : s • (1 : Matrix n n ℂ) ≤ filledRight hX.isHermitian) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : ℝ, 1 ≤ v →
      ‖₂(residual hX.isHermitian Y G Z v)‖ ≤ K / v := by
  let Pi := 1 - kernelProjection hX.isHermitian
  let L := (1 : Matrix n n ℂ) ⊗ₖ Z
  let R := Gᵀ ⊗ₖ (1 : Matrix n n ℂ)
  let K := (‖L‖ + ‖R‖) * (s⁻¹ * ‖₂(Y * Pi).vec‖) + ‖₂(Z * Pi).vec‖
  refine ⟨K, by dsimp [K]; positivity, ?_⟩
  intro v hv
  have hv0 : 0 < v := zero_lt_one.trans_le hv
  let A := pencil Y (filledRight hX.isHermitian) v
  let C := pencil Z G v
  have hA : ‖A⁻¹‖ ≤ (v * s)⁻¹ :=
    (norm_inv_le_of_floor (add_pos hp (mul_pos hv0 hs)) (pencil_floor hYL hXR hv0.le)).trans
      (inv_anti₀ (mul_pos hv0 hs) (le_add_of_nonneg_left hp.le))
  have hC : ‖C‖ ≤ v * (‖L‖ + ‖R‖) := by
    change ‖L + (v : ℂ) • R‖ ≤ _
    calc
      _ ≤ ‖L‖ + ‖(v : ℂ) • R‖ := norm_add_le _ _
      _ = ‖L‖ + v * ‖R‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hv0.le]
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add (by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hv (norm_nonneg L)) le_rfl
  have hCA : ‖C‖ * ‖A⁻¹‖ ≤ (‖L‖ + ‖R‖) * s⁻¹ := by
    calc
      _ ≤ (v * (‖L‖ + ‖R‖)) * (v * s)⁻¹ :=
        mul_le_mul hC hA (norm_nonneg _) (by positivity)
      _ = _ := by field_simp [hv0.ne', hs.ne']
  have hprod : ‖₂(C *ᵥ (A⁻¹ *ᵥ (Y * Pi).vec))‖ ≤
      ((‖L‖ + ‖R‖) * s⁻¹) * ‖₂(Y * Pi).vec‖ := by
    calc
      _ ≤ ‖C‖ * ‖₂(A⁻¹ *ᵥ (Y * Pi).vec)‖ :=
        C.l2_opNorm_mulVec (WithLp.toLp 2 _)
      _ ≤ ‖C‖ * (‖A⁻¹‖ * ‖₂(Y * Pi).vec‖) :=
        mul_le_mul_of_nonneg_left ((A⁻¹).l2_opNorm_mulVec (WithLp.toLp 2 _)) (norm_nonneg _)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hCA (norm_nonneg _)
  have hcancel : (v : ℂ) • residual hX.isHermitian Y G Z v =
      C *ᵥ (A⁻¹ *ᵥ (Y * Pi).vec) - (Z * Pi).vec :=
    smul_residual hX hY hG hker hv0.le
  have hbound : v * ‖₂(residual hX.isHermitian Y G Z v)‖ ≤ K := by
    calc
      _ = ‖₂((v : ℂ) • residual hX.isHermitian Y G Z v)‖ := by
        rw [WithLp.toLp_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hv0.le]
      _ ≤ ‖₂(C *ᵥ (A⁻¹ *ᵥ (Y * Pi).vec))‖ + ‖₂(Z * Pi).vec‖ := by
        rw [hcancel, WithLp.toLp_sub]
        exact norm_sub_le _ _
      _ ≤ K := by
        simpa only [K, mul_assoc] using add_le_add hprod (le_rfl : ‖₂(Z * Pi).vec‖ ≤ _)
  exact (le_div_iff₀ hv0).mpr (by simpa only [mul_comm] using hbound)

private theorem shifted_floor {X Y G Z : Matrix n n ℂ} (hX : X.IsHermitian)
    {p s δ t v : ℝ} (hp : 0 < p) (hs : 0 < s)
    (hYL : p • (1 : Matrix n n ℂ) ≤ Y)
    (hXR : s • (1 : Matrix n n ℂ) ≤ filledRight hX)
    (hYEnd : (Y + Z).PosSemidef) (hXEnd : (X + G + kernelProjection hX).PosSemidef)
    (hδ : 0 < δ) (ht : 0 ≤ t) (hδt : δ ≤ 1 - t) (hv : 0 ≤ v) :
    (δ * p + v * (δ * s)) • (1 : Matrix (n × n) (n × n) ℂ) ≤
      pencil (Y + (t : ℂ) • Z) (X + (t : ℂ) • G + kernelProjection hX) v := by
  have hRend : (filledRight hX + G).PosSemidef := by
    simpa only [filledRight, add_right_comm X (kernelProjection hX) G] using hXEnd
  have hRt := affine_floor hs.le hXR hRend ht hδt hδ
  rw [show X + (t : ℂ) • G + kernelProjection hX =
    filledRight hX + (t : ℂ) • G by unfold filledRight; abel]
  exact pencil_floor (affine_floor hp.le hYL hYEnd ht hδt hδ) hRt hv

/-- The inverse square has a common cubic envelope for 0 ≤ t ≤ 1 - δ. -/
theorem norm_squareIntegrand_le {X Y G Z : Matrix n n ℂ}
    (hX : X.PosSemidef) (hY : Y.PosDef) (hG : G.IsHermitian)
    (hker : ∀ z : n → ℂ, X *ᵥ z = 0 → G *ᵥ z = 0)
    {p s δ : ℝ} (hp : 0 < p) (hs : 0 < s) (hδ : 0 < δ)
    (hYL : p • (1 : Matrix n n ℂ) ≤ Y)
    (hXR : s • (1 : Matrix n n ℂ) ≤ filledRight hX.isHermitian)
    (hYEnd : (Y + Z).PosSemidef)
    (hXEnd : (X + G + kernelProjection hX.isHermitian).PosSemidef) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t v : ℝ), 0 ≤ t → δ ≤ 1 - t → 1 ≤ v →
      ‖squareIntegrand hX.isHermitian Y G Z t v‖ ≤ C / v ^ 3 := by
  obtain ⟨K, hK, hres⟩ := norm_residual_le hX hY hG hker hp hs hYL hXR
  refine ⟨(δ * s)⁻¹ * K ^ 2, by positivity, ?_⟩
  intro t v ht hδt hv
  have hv0 : 0 < v := zero_lt_one.trans_le hv
  let D := pencil (Y + (t : ℂ) • Z)
    (X + (t : ℂ) • G + kernelProjection hX.isHermitian) v
  let b := residual hX.isHermitian Y G Z v
  have hprod : 0 < v * (δ * s) := mul_pos hv0 (mul_pos hδ hs)
  have hD : ‖D⁻¹‖ ≤ (v * (δ * s))⁻¹ :=
    (norm_inv_le_of_floor (add_pos (mul_pos hδ hp) hprod)
      (shifted_floor hX.isHermitian hp hs hYL hXR hYEnd hXEnd hδ ht hδt hv0.le)).trans
        (inv_anti₀ hprod (le_add_of_nonneg_left (mul_pos hδ hp).le))
  have hb : ‖₂b‖ ^ 2 ≤ (K / v) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (div_nonneg hK hv0.le)).mpr (hres v hv)
  change ‖RHLinalg.hermForm D⁻¹ b‖ ≤ _
  calc
    _ ≤ ‖D⁻¹‖ * ‖₂b‖ ^ 2 := norm_hermForm_le D⁻¹ b
    _ ≤ (v * (δ * s))⁻¹ * (K / v) ^ 2 :=
      mul_le_mul hD hb (sq_nonneg _) (inv_nonneg.mpr hprod.le)
    _ = _ := by field_simp [hv0.ne', hδ.ne', hs.ne']

end Tail

section Integration

private theorem continuous_pencil (Y R : Matrix n n ℂ) :
    Continuous (pencil Y R) := by
  unfold pencil
  fun_prop

private theorem continuousOn_pencil_inv (Y R : Matrix n n ℂ)
    (h : ∀ v : ℝ, 0 ≤ v → (pencil Y R v).PosDef) :
    ContinuousOn (fun v => (pencil Y R v)⁻¹) (Ici 0) := by
  intro v hv
  have hd : (pencil Y R v).det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (h v hv).isUnit).ne_zero
  have hi : ContinuousAt (fun M : Matrix (n × n) (n × n) ℂ => M⁻¹) (pencil Y R v) :=
    continuousAt_matrix_inv _ (by simpa only [Ring.inverse_eq_inv'] using continuousAt_inv₀ hd)
  exact (hi.comp (continuous_pencil Y R).continuousAt).continuousWithinAt

private theorem continuousOn_squareIntegrand {X Y G Z : Matrix n n ℂ}
    (hX : X.PosSemidef) (hY : Y.PosDef) (t : ℝ)
    (hD : ∀ v : ℝ, 0 ≤ v →
      (pencil (Y + (t : ℂ) • Z) (X + (t : ℂ) • G + kernelProjection hX.isHermitian) v).PosDef) :
    ContinuousOn (squareIntegrand hX.isHermitian Y G Z t) (Ici 0) := by
  have hA := continuousOn_pencil_inv Y (filledRight hX.isHermitian)
    (fun _ hv => pencil_posDef hX hY hv)
  have hDinv := continuousOn_pencil_inv (Y + (t : ℂ) • Z)
    (X + (t : ℂ) • G + kernelProjection hX.isHermitian) hD
  rw [continuousOn_iff_continuous_domRestrict] at hA hDinv ⊢
  have hC : Continuous (fun v : Ici (0 : ℝ) => pencil Z G v.val) :=
    (continuous_pencil Z G).comp continuous_subtype_val
  have hb : Continuous (fun v : Ici (0 : ℝ) => residual hX.isHermitian Y G Z v.val) :=
    continuous_const.sub (hC.matrix_mulVec (hA.matrix_mulVec continuous_const))
  change Continuous (fun v : Ici (0 : ℝ) =>
    (star (residual hX.isHermitian Y G Z v.val) ⬝ᵥ
      ((pencil (Y + (t : ℂ) • Z)
        (X + (t : ℂ) • G + kernelProjection hX.isHermitian) v.val)⁻¹ *ᵥ
          residual hX.isHermitian Y G Z v.val)).re)
  have hstar : Continuous (fun v : Ici (0 : ℝ) => star (residual hX.isHermitian Y G Z v.val)) :=
    continuous_pi fun k => (continuous_star.comp ((continuous_apply k).comp hb))
  exact Complex.continuous_re.comp (hstar.dotProduct (hDinv.matrix_mulVec hb))

/-- The square coefficient is absolutely integrable at every point of the
nonnegative path bounded away from the endpoint. -/
theorem integrableOn_squareIntegrand {X Y G Z : Matrix n n ℂ}
    (hX : X.PosSemidef) (hY : Y.PosDef) (hG : G.IsHermitian)
    (hker : ∀ z : n → ℂ, X *ᵥ z = 0 → G *ᵥ z = 0)
    {p s δ t : ℝ} (hp : 0 < p) (hs : 0 < s) (hδ : 0 < δ)
    (hYL : p • (1 : Matrix n n ℂ) ≤ Y)
    (hXR : s • (1 : Matrix n n ℂ) ≤ filledRight hX.isHermitian)
    (hYEnd : (Y + Z).PosSemidef)
    (hXEnd : (X + G + kernelProjection hX.isHermitian).PosSemidef)
    (ht : 0 ≤ t) (hδt : δ ≤ 1 - t) :
    IntegrableOn (squareIntegrand hX.isHermitian Y G Z t) (Ioi 0) := by
  obtain ⟨C, _, htail⟩ :=
    norm_squareIntegrand_le hX hY hG hker hp hs hδ hYL hXR hYEnd hXEnd
  have hcont : ContinuousOn (squareIntegrand hX.isHermitian Y G Z t) (Ici 0) := by
    apply continuousOn_squareIntegrand hX hY
    intro v hv
    exact posDef_of_floor (add_pos_of_pos_of_nonneg (mul_pos hδ hp)
          (mul_nonneg hv (mul_pos hδ hs).le))
        (shifted_floor hX.isHermitian hp hs hYL hXR hYEnd hXEnd hδ ht hδt hv)
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
  constructor
  · have hc : ContinuousOn (squareIntegrand hX.isHermitian Y G Z t) (Icc 0 1) :=
      hcont.mono (fun _ hv => hv.1)
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  · have hpow : IntegrableOn (fun v : ℝ => C * v ^ (-(3 : ℝ))) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num : (-(3 : ℝ)) < -1) zero_lt_one).const_mul C
    refine hpow.mono' ((hcont.mono ?_).aestronglyMeasurable measurableSet_Ioi) ?_
    · exact fun _ hv => (zero_lt_one.trans (mem_Ioi.mp hv)).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv1 : 1 < v := hv
      rw [Real.rpow_neg (zero_lt_one.trans hv1).le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, ← div_eq_mul_inv]
      exact htail t v ht hδt hv1.le

end Integration

section PhysicalSupport

theorem kernel_mono_of_le {L U : Matrix n n ℂ} (hL : L.PosSemidef) (hLU : L ≤ U)
    {w : n → ℂ} (hw : U *ᵥ w = 0) : L *ᵥ w = 0 := by
  apply hL.dotProduct_mulVec_zero_iff.mp
  apply le_antisymm _ (hL.dotProduct_mulVec_nonneg w)
  have h := (Matrix.le_iff.mp hLU).dotProduct_mulVec_nonneg w
  simpa only [Matrix.sub_mulVec, hw, zero_sub, dotProduct_neg, neg_nonneg] using h

theorem kernelProjection_posSemidef {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    (kernelProjection hX).PosSemidef := by
  simpa only [(kernelProjection_isHermitian hX).eq, kernelProjection_idempotent] using
    Matrix.posSemidef_conjTranspose_mul_self (kernelProjection hX)

theorem filledRight_posDef {X : Matrix n n ℂ} (hX : X.PosSemidef) :
    (filledRight hX.isHermitian).PosDef := by
  let E := kernelProjection hX.isHermitian
  have hE : E.PosSemidef := kernelProjection_posSemidef hX.isHermitian
  change (X + E).PosDef
  apply (hX.add hE).posDef_iff_isUnit.mpr
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply isUnit_iff_ne_zero.mpr
  intro hdet
  obtain ⟨w, hw, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hwX : X *ᵥ w = 0 := kernel_mono_of_le hX (le_add_of_nonneg_right hE.nonneg) hw0
  have hwE : E *ᵥ w = 0 := by simpa only [Matrix.add_mulVec, hwX, zero_add] using hw0
  exact hw (((kernelProjection_mulVec_eq_self_iff hX.isHermitian w).mpr hwX).symm.trans hwE)

theorem partialTraceRight_mono {a e : Type*} [Fintype e]
    {X R : Matrix (a × e) (a × e) ℂ} (h : X ≤ R) :
    partialTraceRight X ≤ partialTraceRight R := by
  have hpos := partialTraceRight_posSemidef (Matrix.le_iff.mp h)
  have he : partialTraceRight (R - X) + partialTraceRight X = partialTraceRight R := by
    rw [← partialTraceRight_add, sub_add_cancel]
  rw [← he]
  exact le_add_of_nonneg_left hpos.nonneg

private theorem common_kernel_on_segment {X R : Matrix n n ℂ}
    (hX : X.PosSemidef) (hR : R.PosSemidef) {B t : ℝ}
    (hdom : R ≤ B • X) (ht : 0 ≤ t) (ht1 : t < 1) :
    ∀ w : n → ℂ, X *ᵥ w = 0 ↔ (X + (t : ℂ) • (R - X)) *ᵥ w = 0 := by
  intro w
  have he : X + (t : ℂ) • (R - X) = (1 - t) • X + t • R := by
    rw [Complex.coe_smul]; module
  constructor
  · intro hw
    have hBw : (B • X) *ᵥ w = 0 := by rw [Matrix.smul_mulVec, hw, smul_zero]
    have hRw : R *ᵥ w = 0 := kernel_mono_of_le hR hdom hBw
    simp only [he, Matrix.add_mulVec, Matrix.smul_mulVec, hw, hRw, smul_zero, add_zero]
  · rw [he]
    intro hw
    have h0 : ((1 - t) • X) *ᵥ w = 0 :=
      kernel_mono_of_le (hX.smul (sub_nonneg.mpr ht1.le))
        (le_add_of_nonneg_right (hR.smul ht).nonneg) hw
    rw [Matrix.smul_mulVec] at h0
    exact (smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr ht1.ne.symm)

open scoped Matrix.Norms.L2Operator

attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace in
private theorem exists_pos_floor [Nonempty n] {M : Matrix n n ℂ} (hM : M.PosDef) :
    ∃ c : ℝ, 0 < c ∧ c • (1 : Matrix n n ℂ) ≤ M := by
  simpa only [Algebra.algebraMap_eq_smul_one] using
    (CFC.exists_pos_algebraMap_le_iff M hM.isHermitian.isSelfAdjoint).mpr
      (fun x hx => hM.isStrictlyPositive.spectrum_pos hx)

attribute [-instance] instTopologicalSpaceMatrix Matrix.instUniformSpace in
theorem exists_domination [Nonempty n] {X R : Matrix n n ℂ}
    (hX : X.PosSemidef) (hR : R.PosSemidef)
    (hSupport : ∀ w : n → ℂ, X *ᵥ w = 0 → R *ᵥ w = 0) :
    ∃ B : ℝ, R ≤ B • X := by
  let E := kernelProjection hX.isHermitian
  let Pi : Matrix n n ℂ := 1 - E
  have hPi : Piᴴ = Pi := by
    simp only [Pi, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      show Eᴴ = E from (kernelProjection_isHermitian hX.isHermitian).eq]
  have hPE : Pi * E = 0 := by
    change (1 - E) * E = 0
    rw [sub_mul, one_mul, show E * E = E from kernelProjection_idempotent _, sub_self]
  have hPP : Piᴴ * Pi = Pi := by
    rw [hPi]
    calc
      Pi * Pi = Pi * 1 - Pi * E := mul_sub Pi 1 E
      _ = Pi := by rw [mul_one, hPE, sub_zero]
  have hPX : Pi * X = X := supportProjection_mul hX.isHermitian hX.isHermitian
    (fun _ hw => hw)
  have hPR : Pi * R = R := supportProjection_mul hX.isHermitian hR.isHermitian hSupport
  have hXP : X * Pi = X := by
    change X * (1 - E) = X
    rw [mul_sub, mul_one, show X * E = 0 from
      mul_kernelProjection_eq_zero hX.isHermitian (fun _ hw => hw), sub_zero]
  have hRP : R * Pi = R := by
    change R * (1 - E) = R
    rw [mul_sub, mul_one, show R * E = 0 from
      mul_kernelProjection_eq_zero hX.isHermitian hSupport, sub_zero]
  have hcompressX : star Pi * filledRight hX.isHermitian * Pi = X := by
    change Piᴴ * (X + E) * Pi = X
    rw [hPi, mul_add, hPX, hPE, add_zero, hXP]
  have hcompressR : star Pi * R * Pi = R := by
    change Piᴴ * R * Pi = R
    rw [hPi, hPR, hRP]
  obtain ⟨s, hs, hfloor⟩ := exists_pos_floor (filledRight_posDef hX)
  have hRle : R ≤ ‖R‖ • (1 : Matrix n n ℂ) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using
      IsSelfAdjoint.le_algebraMap_norm_self R hR.isHermitian.isSelfAdjoint
  have hscalar (c : ℝ) : star Pi * (c • (1 : Matrix n n ℂ)) * Pi = c • Pi := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    change c • (Piᴴ * Pi) = c • Pi
    rw [hPP]
  have hlo : s • Pi ≤ X := by
    simpa only [hscalar s, hcompressX] using star_left_conjugate_le_conjugate hfloor Pi
  have hhi : R ≤ ‖R‖ • Pi := by
    simpa only [hscalar ‖R‖, hcompressR] using star_left_conjugate_le_conjugate hRle Pi
  refine ⟨‖R‖ / s, hhi.trans ?_⟩
  have hh := smul_le_smul_of_nonneg_left hlo (div_nonneg (norm_nonneg R) hs.le)
  rwa [smul_smul, show (‖R‖ / s) * s = ‖R‖ from div_mul_cancel₀ _ hs.ne'] at hh

/-- The joint and retained kernels are fixed along the physical interior path. -/
theorem physical_segment_common_kernels {a e : Type*} [Fintype a] [DecidableEq a]
    [Fintype e] [DecidableEq e] [Nonempty a] [Nonempty e]
    {X R : Matrix (a × e) (a × e) ℂ} (hX : X.PosSemidef) (hR : R.PosSemidef)
    (hSupport : ∀ w : a × e → ℂ, X *ᵥ w = 0 → R *ᵥ w = 0)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    let Xt := X + (t : ℂ) • (R - X)
    (∀ w : a × e → ℂ, X *ᵥ w = 0 ↔ Xt *ᵥ w = 0) ∧
    (∀ u : a → ℂ, partialTraceRight X *ᵥ u = 0 ↔ partialTraceRight Xt *ᵥ u = 0) := by
  intro Xt
  obtain ⟨B, hdom⟩ := exists_domination hX hR hSupport
  have hdomP : partialTraceRight R ≤ B • partialTraceRight X := by
    simpa only [partialTraceRight_smul] using partialTraceRight_mono hdom
  have hsub : partialTraceRight (R - X) = partialTraceRight R - partialTraceRight X := by
    apply eq_sub_iff_add_eq.mpr
    rw [← partialTraceRight_add, sub_add_cancel]
  have hPt : partialTraceRight Xt =
      partialTraceRight X + (t : ℂ) • (partialTraceRight R - partialTraceRight X) := by
    dsimp only [Xt]
    rw [partialTraceRight_add, partialTraceRight_smul, hsub]
  refine ⟨common_kernel_on_segment hX hR hdom ht ht1, ?_⟩
  rw [hPt]
  exact common_kernel_on_segment (partialTraceRight_posSemidef hX)
    (partialTraceRight_posSemidef hR) hdomP ht ht1

/-- Cubic domination and absolute integrability for the physical pair with
the joint fill E_S and the lifted retained fill E_K ⊗ I. -/
theorem physical_squareIntegrand {a e : Type*} [Fintype a] [DecidableEq a]
    [Fintype e] [DecidableEq e] [Nonempty a] [Nonempty e]
    {X R : Matrix (a × e) (a × e) ℂ} (hX : X.PosSemidef) (hR : R.PosSemidef)
    (hSupport : ∀ w : a × e → ℂ, X *ᵥ w = 0 → R *ᵥ w = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    let P := partialTraceRight X
    let Y := (filledRight (partialTraceRight_posSemidef hX).isHermitian) ⊗ₖ
      (1 : Matrix e e ℂ)
    let G := R - X
    let Z := (partialTraceRight G) ⊗ₖ (1 : Matrix e e ℂ)
    ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧
      (∀ v : ℝ, 1 ≤ v → ‖WithLp.toLp 2 (residual hX.isHermitian Y G Z v)‖ ≤ K / v) ∧
      (∀ t v : ℝ, 0 ≤ t → δ ≤ 1 - t → 1 ≤ v →
        ‖squareIntegrand hX.isHermitian Y G Z t v‖ ≤ C / v ^ 3) ∧
      (∀ t : ℝ, 0 ≤ t → δ ≤ 1 - t →
        IntegrableOn (squareIntegrand hX.isHermitian Y G Z t) (Ioi 0)) := by
  intro P Y G Z
  have hP : P.PosSemidef := partialTraceRight_posSemidef hX
  have hG : G.IsHermitian := hR.isHermitian.sub hX.isHermitian
  have hker : ∀ w : a × e → ℂ, X *ᵥ w = 0 → G *ᵥ w = 0 := by
    intro w hw
    change (R - X) *ᵥ w = 0
    rw [Matrix.sub_mulVec, hSupport w hw, hw, sub_self]
  have hY : Y.PosDef := (filledRight_posDef hP).kronecker Matrix.PosDef.one
  have hYEnd : (Y + Z).PosSemidef := by
    have he : partialTraceRight R = P + partialTraceRight G := by
      change partialTraceRight R = partialTraceRight X + partialTraceRight (R - X)
      rw [← partialTraceRight_add, show X + (R - X) = R by abel]
    change ((P + kernelProjection hP.isHermitian) ⊗ₖ (1 : Matrix e e ℂ) +
      partialTraceRight G ⊗ₖ (1 : Matrix e e ℂ)).PosSemidef
    rw [← Matrix.add_kronecker, add_right_comm P, ← he]
    exact ((partialTraceRight_posSemidef hR).add
      (kernelProjection_posSemidef hP.isHermitian)).kronecker Matrix.PosSemidef.one
  have hXEnd : (X + G + kernelProjection hX.isHermitian).PosSemidef := by
    dsimp only [G]
    rw [show X + (R - X) = R by abel]
    exact hR.add (kernelProjection_posSemidef hX.isHermitian)
  obtain ⟨p, hp, hYL⟩ := exists_pos_floor hY
  obtain ⟨s, hs, hXR⟩ := exists_pos_floor (filledRight_posDef hX)
  obtain ⟨K, hK, hres⟩ := norm_residual_le hX hY hG hker hp hs hYL hXR
  obtain ⟨C, hC, htail⟩ :=
    norm_squareIntegrand_le hX hY hG hker hp hs hδ hYL hXR hYEnd hXEnd
  refine ⟨K, C, hK, hC, hres, htail, fun t ht hδt => ?_⟩
  exact integrableOn_squareIntegrand hX hY hG hker hp hs hδ hYL hXR hYEnd hXEnd ht hδt

end PhysicalSupport

/-
On the right-supported space the filled inverse agrees with the inverse of
the restriction. X and G vanish on E_S and are Hermitian. For q any matrix,
right multiplication by Pi_S commutes with the base and direction actions
on q, by pencil_mulVec. It commutes with the base and shifted inverses
because it commutes with those two invertible pencils. In the physical case
the lift of Pi_K also commutes with the two left factors and fixes X and G.
The latter follows from positivity: if u is in ker(T X), the sum over an
environment basis of the nonnegative quadratic forms of X on u ⊗ e_j
vanishes. Each u ⊗ e_j therefore lies in ker X and, by support inclusion,
in ker R. These commutations identify the full-space square at t = 0 with
the supported squared norm of z_v, and the full-space shifted square with
the supported remainder integrand at t > 0. This identification is given
here as a mathematical argument.
-/

end PetzFilledPencilTail
