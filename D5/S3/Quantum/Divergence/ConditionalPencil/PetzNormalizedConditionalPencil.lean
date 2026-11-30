/- GID: D5/S3/Quantum/Divergence/ConditionalPencil/PetzNormalizedConditionalPencil
   generality: G
   mirror-B: D5/B/S3/Quantum/Divergence/ConditionalPencil/PetzNormalizedConditionalPencil
   mirror-E: none(waiver:finite-matrix-proof)
   anchors: []
   utility: none
   digest: Congruence normalizes the filled pencil and preserves its physical support. -/

import D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilTail
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Tactic.Module

/-
Normalization of the filled conditional pencil.

Write S = sqrt(A) and Q = S⁻¹, so Q A Q = 1. Congruence of the endpoint
comparison by Q gives 0 ≤ U ≤ 1 for U = B⁻¹ • (Q (A + C) Q).
For H = 1 + (t B / (1 - t)) • U, multiplication by S on both sides of
(1 - t) • H gives A + t • C. Inverting this congruence gives the
resolvent square on z = Q *ᵥ residual. At t = 0 the middle inverse is
the identity. The physical support projection acts on both sides of a
joint matrix before column vectorization.

-/

set_option autoImplicit false

noncomputable section

open Matrix Set
open scoped ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator
open PetzFilledConditionalResolvent
  (filledRight kernelProjection kernelProjection_idempotent
    kernelProjection_isHermitian kernelProjection_mulVec_eq_self_iff pencil
    pencil_mulVec pencil_posDef)
open PetzFilledPencilTail (residual squareIntegrand filledRight_posDef kernelProjection_posSemidef)
open PetzFilledPencilRemainder (pencil_affine)
open D5.S3.Quantum.Information.PartialTraceMutualInformation
  (partialTraceRight partialTraceRight_add partialTraceRight_posSemidef trace_partialTraceRight)
open D5.S3.Quantum.Divergence.ConditionalHockeyStickOrthogonalReduction
  (partialTraceRight_smul)

namespace PetzNormalizedConditionalPencil

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The inverse of the positive CFC square root. -/
def inverseSqrt (A : Matrix n n ℂ) : Matrix n n ℂ :=
  (CFC.sqrt A)⁻¹

private theorem sqrt_det_isUnit {A : Matrix n n ℂ} (hA : A.PosDef) :
    IsUnit (CFC.sqrt A).det := by
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply isUnit_mul_self_iff.mp
  rw [CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  exact hA.isUnit

private theorem inverseSqrt_isHermitian (A : Matrix n n ℂ) :
    (inverseSqrt A).IsHermitian := by
  have hS := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  change ((CFC.sqrt A)⁻¹)ᴴ = (CFC.sqrt A)⁻¹
  rw [Matrix.conjTranspose_nonsing_inv, hS.eq]

/-- The normalized endpoint pencil on the full column-vectorized space. -/
def normalizedOperator {X : Matrix n n ℂ} (hX : X.IsHermitian)
    (Y G Z : Matrix n n ℂ) (B v : ℝ) : Matrix (n × n) (n × n) ℂ :=
  let A := pencil Y (filledRight hX) v
  let Q := inverseSqrt A
  B⁻¹ • (Q * (A + pencil Z G v) * Q)

/-- The normalized vector uses the residual in the exact filled remainder. -/
def normalizedResidual {X : Matrix n n ℂ} (hX : X.IsHermitian)
    (Y G Z : Matrix n n ℂ) (v : ℝ) : n × n → ℂ :=
  inverseSqrt (pencil Y (filledRight hX) v) *ᵥ residual hX Y G Z v

private theorem squareIntegrand_eq_affine {X : Matrix n n ℂ} (hX : X.IsHermitian)
    (Y G Z : Matrix n n ℂ) (t v : ℝ) :
    squareIntegrand hX Y G Z t v =
      RHLinalg.hermForm (pencil Y (filledRight hX) v + t • pencil Z G v)⁻¹
        (residual hX Y G Z v) := by
  unfold squareIntegrand
  rw [show X + (t : ℂ) • G + kernelProjection hX =
      filledRight hX + (t : ℂ) • G by unfold filledRight; abel,
    pencil_affine, Complex.coe_smul]

omit [DecidableEq n] in
private theorem hermForm_smul (s : ℝ) (M : Matrix n n ℂ) (w : n → ℂ) :
    RHLinalg.hermForm (s • M) w = s * RHLinalg.hermForm M w := by
  change (star w ⬝ᵥ ((s • M) *ᵥ w)).re = s * (star w ⬝ᵥ (M *ᵥ w)).re
  rw [← Complex.coe_smul]
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Loewner bounds for the normalized operator and the exact resolvent square.
The same factorization also applies at the base point `t = 0`. -/
theorem normalized_square {X Y G Z : Matrix n n ℂ} (hX : X.IsHermitian) {B v : ℝ}
    (hB : 0 < B) (hA : (pencil Y (filledRight hX) v).PosDef)
    (hEnd : 0 ≤ pencil Y (filledRight hX) v + pencil Z G v)
    (hUpper : pencil Y (filledRight hX) v + pencil Z G v ≤
      B • pencil Y (filledRight hX) v) :
    let U := normalizedOperator hX Y G Z B v
    let z := normalizedResidual hX Y G Z v
    0 ≤ U ∧ U ≤ 1 ∧ ∀ t : ℝ, 0 ≤ t → t < 1 →
      squareIntegrand hX Y G Z t v =
        (1 - t)⁻¹ * RHLinalg.hermForm (1 + (t * B / (1 - t)) • U)⁻¹ z := by
  intro U z
  let A := pencil Y (filledRight hX) v
  let C := pencil Z G v
  change A.PosDef at hA
  change 0 ≤ A + C at hEnd
  change A + C ≤ B • A at hUpper
  let S := CFC.sqrt A
  let Q := inverseSqrt A
  have hSS : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hSQ : S * Q = 1 := Matrix.mul_nonsing_inv _ (sqrt_det_isUnit hA)
  have hQS : Q * S = 1 := Matrix.nonsing_inv_mul _ (sqrt_det_isUnit hA)
  have hQ : Qᴴ = Q := (inverseSqrt_isHermitian A).eq
  have hQAQ : Q * A * Q = 1 := by
    rw [← hSS, ← Matrix.mul_assoc Q S S, hQS, Matrix.one_mul, hSQ]
  have hU : U = B⁻¹ • (Q * (A + C) * Q) := rfl
  have hU0 : 0 ≤ U := by
    rw [hU]
    apply Matrix.PosSemidef.nonneg
    apply Matrix.PosSemidef.smul _ (inv_nonneg.mpr hB.le)
    simpa only [hQ] using (Matrix.nonneg_iff_posSemidef.mp hEnd).conjTranspose_mul_mul_same Q
  have hU1 : U ≤ 1 := by
    have hCongr : Q * (A + C) * Q ≤ B • (1 : Matrix (n × n) (n × n) ℂ) := by
      simpa only [Matrix.star_eq_conjTranspose, hQ, Matrix.mul_smul, Matrix.smul_mul, hQAQ]
        using star_left_conjugate_le_conjugate hUpper Q
    have h := smul_le_smul_of_nonneg_left hCongr (inv_nonneg.mpr hB.le)
    simpa only [← hU, smul_smul, inv_mul_cancel₀ hB.ne', one_smul] using h
  refine ⟨hU0, hU1, ?_⟩
  intro t ht ht1
  let H : Matrix (n × n) (n × n) ℂ := 1 + (t * B / (1 - t)) • U
  have hs : 0 < 1 - t := sub_pos.mpr ht1
  have hH : H.PosDef :=
    Matrix.PosDef.one.add_posSemidef
      ((Matrix.nonneg_iff_posSemidef.mp hU0).smul (div_nonneg (mul_nonneg ht hB.le) hs.le))
  have hscale : (1 - t) • H = (1 - t) • (1 : Matrix (n × n) (n × n) ℂ) +
      t • (Q * (A + C) * Q) := by
    have hscalar : ((1 - t) * (t * B / (1 - t))) * B⁻¹ = t := by
      field_simp [hs.ne', hB.ne'] <;> ring
    simp only [H, hU, smul_add, smul_smul, ← mul_assoc (1 - t), hscalar]
  have hScongr : S * (Q * (A + C) * Q) * S = A + C := by
    calc
      _ = (S * Q) * (A + C) * (Q * S) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hSQ, hQS, Matrix.one_mul, Matrix.mul_one]
  have hD : A + t • C = S * ((1 - t) • H) * S := by
    rw [hscale, Matrix.mul_add, Matrix.add_mul]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hSS, hScongr]
    module
  have hHinv : ((1 - t) • H)⁻¹ = (1 - t)⁻¹ • H⁻¹ := by
    letI : Invertible ((1 - t : ℝ) : ℂ) :=
      invertibleOfNonzero (Complex.ofReal_ne_zero.mpr hs.ne')
    simpa only [invOf_eq_inv, ← Complex.ofReal_inv, Complex.coe_smul] using
      Matrix.inv_smul (A := H) ((1 - t : ℝ) : ℂ)
        ((Matrix.isUnit_iff_isUnit_det H).mp hH.isUnit)
  have hDinv : (A + t • C)⁻¹ = Qᴴ * ((1 - t)⁻¹ • H⁻¹) * Q := by
    rw [hD, hQ]
    simp only [Matrix.mul_inv_rev, hHinv, Matrix.mul_assoc, Q, inverseSqrt, S]
  rw [squareIntegrand_eq_affine]
  change RHLinalg.hermForm (A + t • C)⁻¹ (residual hX Y G Z v) =
    (1 - t)⁻¹ * RHLinalg.hermForm H⁻¹ z
  rw [hDinv, RHLinalg.hermForm_conj, hermForm_smul] <;> rfl

/-- At the base point the square is the squared Euclidean norm of the
normalized residual. No endpoint domination hypothesis is needed. -/
theorem norm_normalizedResidual_sq {X Y G Z : Matrix n n ℂ} (hX : X.IsHermitian)
    {v : ℝ} (hA : (pencil Y (filledRight hX) v).PosDef) :
    ‖WithLp.toLp 2 (normalizedResidual hX Y G Z v)‖ ^ 2 = squareIntegrand hX Y G Z 0 v := by
  let A := pencil Y (filledRight hX) v
  let Q := inverseSqrt A
  have hInv : A⁻¹ = Qᴴ * (1 : Matrix (n × n) (n × n) ℂ) * Q := by
    rw [(inverseSqrt_isHermitian A).eq, Matrix.mul_one]
    change A⁻¹ = (CFC.sqrt A)⁻¹ * (CFC.sqrt A)⁻¹
    rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg]
  rw [squareIntegrand_eq_affine, zero_smul, add_zero]
  change ‖WithLp.toLp 2 (Q *ᵥ residual hX Y G Z v)‖ ^ 2 =
    RHLinalg.hermForm A⁻¹ (residual hX Y G Z v)
  rw [hInv, RHLinalg.hermForm_conj, RHLinalg.hermForm_one, EuclideanSpace.norm_sq_eq] <;> rfl

section Continuity

private theorem continuous_pencil (Y M : Matrix n n ℂ) : Continuous (pencil Y M) := by
  unfold pencil
  fun_prop

private theorem continuousAt_inv_of_det_isUnit (A : Matrix n n ℂ) (hA : IsUnit A.det) :
    ContinuousAt (fun M : Matrix n n ℂ => M⁻¹) A := by
  apply continuousAt_matrix_inv
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ hA.ne_zero

private theorem continuousOn_inverseSqrt :
    ContinuousOn (inverseSqrt (n := n)) {A | A.PosDef} := by
  intro A hA
  change A.PosDef at hA
  have hroot := (CFC.continuousOn_sqrt (A := Matrix n n ℂ)) A hA.posSemidef.nonneg
  exact (continuousAt_inv_of_det_isUnit _ (sqrt_det_isUnit hA)).comp_continuousWithinAt
    (hroot.mono (fun _ hM => (show Matrix.PosDef _ from hM).posSemidef.nonneg))

/-- Continuity of the normalized pencil on the closed positive axis. -/
theorem continuousOn_normalizedOperator {X Y G Z : Matrix n n ℂ}
    (hX : X.PosSemidef) (hY : Y.PosDef) (B : ℝ) :
    ContinuousOn (normalizedOperator hX.isHermitian Y G Z B) (Ici 0) := by
  have hA := (continuous_pencil Y (filledRight hX.isHermitian)).continuousOn (s := Ici 0)
  have hQ : ContinuousOn (fun v => inverseSqrt (pencil Y (filledRight hX.isHermitian) v))
      (Ici 0) :=
    continuousOn_inverseSqrt.comp hA (fun _ hv => pencil_posDef hX hY hv)
  have hC := (continuous_pencil Z G).continuousOn (s := Ici 0)
  exact ((hQ.mul (hA.add hC)).mul hQ).const_smul B⁻¹

/-- Continuity of the normalized residual in Euclidean norm. -/
theorem continuousOn_normalizedResidual {X Y G Z : Matrix n n ℂ}
    (hX : X.PosSemidef) (hY : Y.PosDef) :
    ContinuousOn (fun v => (WithLp.toLp 2 (normalizedResidual hX.isHermitian Y G Z v) :
      EuclideanSpace ℂ (n × n))) (Ici 0) := by
  let A := pencil Y (filledRight hX.isHermitian)
  have hA : Continuous A := continuous_pencil _ _
  have hPD (v : ℝ) (hv : v ∈ Ici (0 : ℝ)) : (A v).PosDef := pencil_posDef hX hY hv
  have hAi : ContinuousOn (fun v => (A v)⁻¹) (Ici 0) := by
    intro v hv
    exact ((continuousAt_inv_of_det_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).mp
      (hPD v hv).isUnit)).comp hA.continuousAt).continuousWithinAt
  have hQ : ContinuousOn (fun v => inverseSqrt (A v)) (Ici 0) :=
    continuousOn_inverseSqrt.comp hA.continuousOn hPD
  rw [continuousOn_iff_continuous_domRestrict] at hAi hQ ⊢
  have hC : Continuous (fun v : Ici (0 : ℝ) => pencil Z G v.val) :=
    (continuous_pencil Z G).comp continuous_subtype_val
  have hb : Continuous (fun v : Ici (0 : ℝ) => residual hX.isHermitian Y G Z v.val) :=
    continuous_const.sub (hC.matrix_mulVec (hAi.matrix_mulVec continuous_const))
  change Continuous (fun v : Ici (0 : ℝ) =>
    (WithLp.toLp 2 (inverseSqrt (A v.val) *ᵥ residual hX.isHermitian Y G Z v.val) :
      EuclideanSpace ℂ (n × n)))
  exact (PiLp.continuous_toLp 2 (fun _ : n × n => ℂ)).comp (hQ.matrix_mulVec hb)

end Continuity

section Order

private theorem kronecker_mono_left {m : Type*} [Fintype m]
    {L M : Matrix n n ℂ} {K : Matrix m m ℂ} (h : L ≤ M) (hK : K.PosSemidef) :
    L ⊗ₖ K ≤ M ⊗ₖ K := by
  have hp := (Matrix.le_iff.mp h).kronecker hK
  have he : (M - L) ⊗ₖ K + L ⊗ₖ K = M ⊗ₖ K := by
    rw [← Matrix.add_kronecker, sub_add_cancel]
  rw [← he]
  exact le_add_of_nonneg_left hp.nonneg

private theorem kronecker_mono_right {m : Type*} [Fintype m]
    {L M : Matrix n n ℂ} {K : Matrix m m ℂ} (h : L ≤ M) (hK : K.PosSemidef) :
    K ⊗ₖ L ≤ K ⊗ₖ M := by
  have hp := hK.kronecker (Matrix.le_iff.mp h)
  have he : K ⊗ₖ (M - L) + K ⊗ₖ L = K ⊗ₖ M := by
    rw [← Matrix.kronecker_add, sub_add_cancel]
  rw [← he]
  exact le_add_of_nonneg_left hp.nonneg

private theorem pencil_mono {Y Y' M M' : Matrix n n ℂ} {v : ℝ}
    (hY : Y ≤ Y') (hM : M ≤ M') (hv : 0 ≤ v) :
    pencil Y M v ≤ pencil Y' M' v := by
  have hMt : Mᵀ ≤ M'ᵀ := Matrix.le_iff.mpr (by
    rw [← Matrix.transpose_sub]
    exact (Matrix.le_iff.mp hM).transpose)
  simp only [pencil, Complex.coe_smul]
  exact add_le_add (kronecker_mono_right hY Matrix.PosSemidef.one)
    (smul_le_smul_of_nonneg_left (kronecker_mono_left hMt Matrix.PosSemidef.one) hv)

/-- Componentwise endpoint order transfers to the filled pencil. -/
theorem filled_endpoint_bounds {X Y G Z : Matrix n n ℂ} (hX : X.IsHermitian)
    {B v : ℝ} (hv : 0 ≤ v)
    (hYL : 0 ≤ Y + Z) (hYU : Y + Z ≤ B • Y)
    (hXL : 0 ≤ filledRight hX + G) (hXU : filledRight hX + G ≤ B • filledRight hX) :
    0 ≤ pencil Y (filledRight hX) v + pencil Z G v ∧
      pencil Y (filledRight hX) v + pencil Z G v ≤ B • pencil Y (filledRight hX) v := by
  have hAdd : pencil (Y + Z) (filledRight hX + G) v =
      pencil Y (filledRight hX) v + pencil Z G v := by
    simpa only [Complex.ofReal_one, one_smul] using pencil_affine Y Z (filledRight hX) G 1 v
  have hZero : pencil (0 : Matrix n n ℂ) 0 v = 0 := by simp [pencil]
  have hScale : pencil (B • Y) (B • filledRight hX) v = B • pencil Y (filledRight hX) v := by
    simp only [pencil, Matrix.transpose_smul, Matrix.kronecker_smul, Matrix.smul_kronecker,
      Complex.coe_smul, smul_add, smul_smul, mul_comm v B]
  rw [← hAdd, ← hScale]
  have hlo := pencil_mono hYL hXL hv
  rw [hZero] at hlo
  exact ⟨hlo, pencil_mono hYU hXU hv⟩

end Order

section Physical

variable {a e : Type*} [Fintype a] [DecidableEq a] [Fintype e] [DecidableEq e]

private theorem mul_kernelProjection_eq_zero {X M : Matrix n n ℂ}
    (hX : X.IsHermitian) (hker : ∀ w : n → ℂ, X *ᵥ w = 0 → M *ᵥ w = 0) :
    M * kernelProjection hX = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro w
  rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  apply hker
  apply (kernelProjection_mulVec_eq_self_iff hX _).mp
  rw [Matrix.mulVec_mulVec, kernelProjection_idempotent]

private theorem kernel_mono {L M : Matrix n n ℂ} (hL : L.PosSemidef) (h : L ≤ M)
    {w : n → ℂ} (hw : M *ᵥ w = 0) : L *ᵥ w = 0 := by
  apply hL.dotProduct_mulVec_zero_iff.mp
  apply le_antisymm _ (hL.dotProduct_mulVec_nonneg w)
  simpa only [Matrix.sub_mulVec, hw, zero_sub, dotProduct_neg, neg_nonneg] using
    (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg w

private theorem mul_kernelProjection_of_domination {X R : Matrix n n ℂ}
    (hX : X.IsHermitian) (hR : R.PosSemidef) {B : ℝ} (hDom : R ≤ B • X) :
    R * kernelProjection hX = 0 := by
  apply mul_kernelProjection_eq_zero hX
  intro w hw
  apply kernel_mono hR hDom
  rw [Matrix.smul_mulVec, hw, smul_zero]

private theorem partialTraceRight_sub (M N : Matrix (a × e) (a × e) ℂ) :
    partialTraceRight (M - N) = partialTraceRight M - partialTraceRight N := by
  apply eq_sub_iff_add_eq.mpr
  rw [← partialTraceRight_add, sub_add_cancel]

private theorem partialTraceRight_mono {M N : Matrix (a × e) (a × e) ℂ} (h : M ≤ N) :
    partialTraceRight M ≤ partialTraceRight N := by
  apply Matrix.le_iff.mpr
  rw [← partialTraceRight_sub]
  exact partialTraceRight_posSemidef (Matrix.le_iff.mp h)

private theorem filled_domination {X R : Matrix n n ℂ} (hX : X.IsHermitian)
    (hR : R.PosSemidef) {B : ℝ} (hB : 1 ≤ B) (hDom : R ≤ B • X) :
    0 ≤ filledRight hX + (R - X) ∧ filledRight hX + (R - X) ≤ B • filledRight hX := by
  let E := kernelProjection hX
  have hE : E.PosSemidef := kernelProjection_posSemidef hX
  have hEnd : filledRight hX + (R - X) = R + E := by
    change X + E + (R - X) = R + E
    abel
  rw [hEnd]
  refine ⟨(hR.add hE).nonneg, ?_⟩
  rw [show B • filledRight hX = B • X + B • E from smul_add B X E]
  exact add_le_add hDom (by simpa only [one_smul] using
    smul_le_smul_of_nonneg_right hB hE.nonneg)

/-- The filled retained reference acting on the joint matrix space. -/
def retainedReference {X : Matrix (a × e) (a × e) ℂ} (hX : X.PosSemidef) :
    Matrix (a × e) (a × e) ℂ :=
  filledRight (partialTraceRight_posSemidef hX).isHermitian ⊗ₖ (1 : Matrix e e ℂ)

theorem retainedReference_posDef {X : Matrix (a × e) (a × e) ℂ} (hX : X.PosSemidef) :
    (retainedReference hX).PosDef :=
  (filledRight_posDef (partialTraceRight_posSemidef hX)).kronecker Matrix.PosDef.one

/-- Endpoint domination on the joint states supplies the hypotheses of the exact
normalization, with the kernel fills obtained from the two actual base states. -/
theorem physical_normalized_square {X R : Matrix (a × e) (a × e) ℂ}
    (hX : X.PosSemidef) (hR : R.PosSemidef) {B v : ℝ}
    (hB : 1 ≤ B) (hDom : R ≤ B • X) (hv : 0 ≤ v) :
    let Y := retainedReference hX
    let G := R - X
    let Z := partialTraceRight G ⊗ₖ (1 : Matrix e e ℂ)
    let A := pencil Y (filledRight hX.isHermitian) v
    let C := pencil Z G v
    let U := normalizedOperator hX.isHermitian Y G Z B v
    let z := normalizedResidual hX.isHermitian Y G Z v
    0 ≤ A + C ∧ A + C ≤ B • A ∧ 0 ≤ U ∧ U ≤ 1 ∧
      ‖WithLp.toLp 2 z‖ ^ 2 = squareIntegrand hX.isHermitian Y G Z 0 v ∧
      ∀ t : ℝ, 0 ≤ t → t < 1 →
        (1 - t) • A ≤ A + t • C ∧
        squareIntegrand hX.isHermitian Y G Z t v =
          (1 - t)⁻¹ * RHLinalg.hermForm (1 + (t * B / (1 - t)) • U)⁻¹ z := by
  intro Y G Z A C U z
  have hP := partialTraceRight_posSemidef hX
  have hQ := partialTraceRight_posSemidef hR
  have hDomP : partialTraceRight R ≤ B • partialTraceRight X := by
    simpa only [partialTraceRight_smul] using partialTraceRight_mono hDom
  have hY : Y.PosDef := retainedReference_posDef hX
  have hA : A.PosDef := pencil_posDef hX hY hv
  obtain ⟨hX0, hXB⟩ := filled_domination hX.isHermitian hR hB hDom
  obtain ⟨hP0, hPB⟩ := filled_domination hP.isHermitian hQ hB hDomP
  have hZ : Y + Z =
      (filledRight hP.isHermitian + (partialTraceRight R - partialTraceRight X)) ⊗ₖ
        (1 : Matrix e e ℂ) := by
    change (filledRight hP.isHermitian ⊗ₖ (1 : Matrix e e ℂ)) +
      (partialTraceRight (R - X) ⊗ₖ (1 : Matrix e e ℂ)) = _
    rw [partialTraceRight_sub, ← Matrix.add_kronecker]
  have hY0 : 0 ≤ Y + Z := by
    rw [hZ]
    exact ((Matrix.nonneg_iff_posSemidef.mp hP0).kronecker Matrix.PosSemidef.one).nonneg
  have hYB : Y + Z ≤ B • Y := by
    rw [hZ]
    simpa only [Y, retainedReference, Matrix.smul_kronecker] using
      (kronecker_mono_left hPB (Matrix.PosSemidef.one (n := e) (R := ℂ)))
  obtain ⟨hEnd, hUpper⟩ := filled_endpoint_bounds hX.isHermitian hv hY0 hYB hX0 hXB
  obtain ⟨hU0, hU1, hFormula⟩ :=
    normalized_square hX.isHermitian (zero_lt_one.trans_le hB) hA hEnd hUpper
  refine ⟨hEnd, hUpper, hU0, hU1, norm_normalizedResidual_sq hX.isHermitian hA,
    fun t ht ht1 => ?_⟩
  refine ⟨?_, hFormula t ht ht1⟩
  have heq : A + t • C = (1 - t) • A + t • (A + C) := by module
  rw [heq]
  exact le_add_of_nonneg_right ((Matrix.nonneg_iff_posSemidef.mp hEnd).smul ht).nonneg

end Physical

section Support

variable {a e : Type*} [Fintype a] [DecidableEq a] [Fintype e] [DecidableEq e]

private def supportMatrix {X : Matrix n n ℂ} (hX : X.IsHermitian) : Matrix n n ℂ :=
  1 - kernelProjection hX

private theorem supportMatrix_isHermitian {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    (supportMatrix hX).IsHermitian :=
  Matrix.isHermitian_one.sub (kernelProjection_isHermitian hX)

private theorem supportMatrix_sq {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    supportMatrix hX * supportMatrix hX = supportMatrix hX := by
  simp only [supportMatrix, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one,
    kernelProjection_idempotent, sub_self, sub_zero]

private theorem mul_supportMatrix {X M : Matrix n n ℂ} (hX : X.IsHermitian)
    (hME : M * kernelProjection hX = 0) : M * supportMatrix hX = M := by
  rw [supportMatrix, Matrix.mul_sub, Matrix.mul_one, hME, sub_zero]

private theorem supportMatrix_mul {X M : Matrix n n ℂ} (hX : X.IsHermitian)
    (hM : M.IsHermitian) (hME : M * kernelProjection hX = 0) :
    supportMatrix hX * M = M := by
  simpa only [Matrix.conjTranspose_mul, hM.eq, (supportMatrix_isHermitian hX).eq] using
    congrArg (fun T : Matrix n n ℂ => Tᴴ) (mul_supportMatrix hX hME)

private theorem supportMatrix_commute {X M : Matrix n n ℂ} (hX : X.IsHermitian)
    (hM : M.IsHermitian) (hME : M * kernelProjection hX = 0) :
    Commute (supportMatrix hX) M :=
  (supportMatrix_mul hX hM hME).trans (mul_supportMatrix hX hME).symm

private theorem supportMatrix_commute_fill {X : Matrix n n ℂ} (hX : X.IsHermitian) :
    Commute (supportMatrix hX) (filledRight hX) := by
  have hXX := supportMatrix_commute hX hX (mul_kernelProjection_eq_zero hX (fun _ h => h))
  have hE : Commute (supportMatrix hX) (kernelProjection hX) :=
    (Commute.one_left _).sub_left (Commute.refl _)
  exact hXX.add_right hE

private theorem embed_commute {P M : Matrix a a ℂ} (h : Commute P M) :
    Commute (P ⊗ₖ (1 : Matrix e e ℂ)) (M ⊗ₖ (1 : Matrix e e ℂ)) := by
  change (P ⊗ₖ _) * (M ⊗ₖ _) = (M ⊗ₖ _) * (P ⊗ₖ _)
  simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, h.eq]

private theorem commute_matrix_inv_right {P M : Matrix n n ℂ}
    (h : Commute P M) (hM : IsUnit M) : Commute P M⁻¹ := by
  obtain ⟨u, rfl⟩ := hM
  simpa only [Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_unit] using h.units_inv_right

private theorem commute_inverseSqrt {P M : Matrix n n ℂ}
    (h : Commute P M) (hM : M.PosDef) : Commute P (inverseSqrt M) := by
  have hs : Commute P (CFC.sqrt M) := by
    rw [CFC.sqrt_eq_real_sqrt M hM.posSemidef.nonneg]
    exact (h.symm.cfcₙ_real Real.sqrt).symm
  exact commute_matrix_inv_right hs ((Matrix.isUnit_iff_isUnit_det _).mpr (sqrt_det_isUnit hM))

private theorem pencil_commute_projection {L P Y M : Matrix n n ℂ}
    (hL : Commute L Y) (hP : Commute P M) (v : ℝ) :
    Commute (Pᵀ ⊗ₖ L) (pencil Y M v) := by
  change (Pᵀ ⊗ₖ L) * pencil Y M v = pencil Y M v * (Pᵀ ⊗ₖ L)
  have hh : Pᵀ * Mᵀ = Mᵀ * Pᵀ := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hP.eq]
  simp only [pencil, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hL.eq, hh]

private theorem projected_mulVec {P M : Matrix n n ℂ} (h : Commute P M)
    {w : n → ℂ} (hw : P *ᵥ w = w) : P *ᵥ (M *ᵥ w) = M *ᵥ w := by
  rw [Matrix.mulVec_mulVec, h.eq, ← Matrix.mulVec_mulVec, hw]

private theorem mul_eq_zero_of_sandwich_zero {M T : Matrix n n ℂ} (hM : M.PosSemidef)
    (h : Tᴴ * M * T = 0) : M * T = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro w
  rw [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  apply hM.dotProduct_mulVec_zero_iff.mp
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec (T *ᵥ w) Tᴴ M, Matrix.mulVec_mulVec w (Tᴴ * M) T, h,
    Matrix.zero_mulVec, dotProduct_zero]

private theorem retainedSupport_mul {P : Matrix a a ℂ} (hP : P.IsHermitian)
    {M : Matrix (a × e) (a × e) ℂ} (hM : M.PosSemidef)
    (h : partialTraceRight M * kernelProjection hP = 0) :
    (supportMatrix hP ⊗ₖ (1 : Matrix e e ℂ)) * M = M := by
  let E := kernelProjection hP
  let T := E ⊗ₖ (1 : Matrix e e ℂ)
  have hE : Eᴴ = E := (kernelProjection_isHermitian hP).eq
  have hT : Tᴴ = T := by
    simp only [T, Matrix.conjTranspose_kronecker, hE, Matrix.conjTranspose_one]
  have hTT : T * T = T := by
    have hEE : E * E = E := kernelProjection_idempotent hP
    simp only [T, ← Matrix.mul_kronecker_mul, hEE, Matrix.mul_one]
  have hPartial : partialTraceRight (M * T) = partialTraceRight M * E := by
    ext i j
    simp only [T, partialTraceRight, Matrix.mul_apply, Matrix.kronecker_apply,
      Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_comm]
    simp only [Finset.sum_mul]
  -- The lifted kernel block has zero trace by partial-trace adjunction.
  have hSandwich : Tᴴ * M * T = 0 := by
    apply (hM.conjTranspose_mul_mul_same T).trace_eq_zero_iff.mp
    have hzero : partialTraceRight M * E = 0 := h
    rw [hT, Matrix.mul_assoc, Matrix.trace_mul_comm T (M * T), Matrix.mul_assoc M T T,
      hTT, ← trace_partialTraceRight (M * T), hPartial, hzero, Matrix.trace_zero]
  have hTM : T * M = 0 := by
    simpa only [Matrix.conjTranspose_mul, hT, hM.isHermitian.eq, Matrix.conjTranspose_zero]
      using congrArg (fun K : Matrix (a × e) (a × e) ℂ => Kᴴ)
        (mul_eq_zero_of_sandwich_zero hM hSandwich)
  have hLift : supportMatrix hP ⊗ₖ (1 : Matrix e e ℂ) = 1 - T := by
    apply eq_sub_iff_add_eq.mpr
    rw [show T = kernelProjection hP ⊗ₖ (1 : Matrix e e ℂ) from rfl,
      ← Matrix.add_kronecker, supportMatrix, sub_add_cancel, Matrix.one_kronecker_one]
  rw [hLift, Matrix.sub_mul, Matrix.one_mul, hTM, sub_zero]

/-- The joint right support and the lifted retained left support, in the
column-vectorized order. -/
def physicalProjection {X : Matrix (a × e) (a × e) ℂ} (hX : X.PosSemidef) :
    Matrix ((a × e) × (a × e)) ((a × e) × (a × e)) ℂ :=
  (supportMatrix hX.isHermitian)ᵀ ⊗ₖ
    (supportMatrix (partialTraceRight_posSemidef hX).isHermitian ⊗ₖ
      (1 : Matrix e e ℂ))

/-- The actual residual and its normalization lie in the physical support.
The normalized operator reduces that support. -/
theorem physical_projection_reduces {X R : Matrix (a × e) (a × e) ℂ}
    (hX : X.PosSemidef) (hR : R.PosSemidef) {B v : ℝ}
    (hDom : R ≤ B • X) (hv : 0 ≤ v) :
    let Y := retainedReference hX
    let G := R - X
    let Z := partialTraceRight G ⊗ₖ (1 : Matrix e e ℂ)
    let P := physicalProjection hX
    P.IsHermitian ∧ P * P = P ∧
      P *ᵥ residual hX.isHermitian Y G Z v = residual hX.isHermitian Y G Z v ∧
      P *ᵥ normalizedResidual hX.isHermitian Y G Z v =
        normalizedResidual hX.isHermitian Y G Z v ∧
      Commute P (normalizedOperator hX.isHermitian Y G Z B v) := by
  intro Y G Z P
  let A := pencil Y (filledRight hX.isHermitian) v
  let C := pencil Z G v
  let S := supportMatrix hX.isHermitian
  let K := supportMatrix (partialTraceRight_posSemidef hX).isHermitian
  let L := K ⊗ₖ (1 : Matrix e e ℂ)
  have hPX := partialTraceRight_posSemidef hX
  have hPR := partialTraceRight_posSemidef hR
  have hDomP : partialTraceRight R ≤ B • partialTraceRight X := by
    simpa only [partialTraceRight_smul] using partialTraceRight_mono hDom
  have hXX := mul_kernelProjection_eq_zero hX.isHermitian (fun _ hw => hw)
  have hRX := mul_kernelProjection_of_domination hX.isHermitian hR hDom
  have hPP := mul_kernelProjection_eq_zero hPX.isHermitian (fun _ hw => hw)
  have hRP := mul_kernelProjection_of_domination hPX.isHermitian hPR hDomP
  have hXfix : P *ᵥ X.vec = X.vec := by
    change (Sᵀ ⊗ₖ L) *ᵥ X.vec = X.vec
    rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose,
      retainedSupport_mul hPX.isHermitian hX hPP, mul_supportMatrix hX.isHermitian hXX]
  have hRfix : P *ᵥ R.vec = R.vec := by
    change (Sᵀ ⊗ₖ L) *ᵥ R.vec = R.vec
    rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose,
      retainedSupport_mul hPX.isHermitian hR hRP, mul_supportMatrix hX.isHermitian hRX]
  have hGfix : P *ᵥ G.vec = G.vec := by
    change P *ᵥ (R - X).vec = (R - X).vec
    rw [Matrix.vec_sub, Matrix.mulVec_sub, hRfix, hXfix]
  have hLY : Commute L Y := embed_commute (supportMatrix_commute_fill hPX.isHermitian)
  have hLZ : Commute L Z := by
    change Commute L (partialTraceRight (R - X) ⊗ₖ (1 : Matrix e e ℂ))
    rw [partialTraceRight_sub]
    exact embed_commute ((supportMatrix_commute hPX.isHermitian hPR.isHermitian hRP).sub_right
      (supportMatrix_commute hPX.isHermitian hPX.isHermitian hPP))
  have hSG : Commute S G :=
    (supportMatrix_commute hX.isHermitian hR.isHermitian hRX).sub_right
      (supportMatrix_commute hX.isHermitian hX.isHermitian hXX)
  have hPA : Commute P A :=
    pencil_commute_projection hLY (supportMatrix_commute_fill hX.isHermitian) v
  have hPC : Commute P C := pencil_commute_projection hLZ hSG v
  have hY : Y.PosDef := retainedReference_posDef hX
  have hA : A.PosDef := pencil_posDef hX hY hv
  have hPi := commute_matrix_inv_right hPA hA.isUnit
  have hPQ := commute_inverseSqrt hPA hA
  have hres : P *ᵥ residual hX.isHermitian Y G Z v = residual hX.isHermitian Y G Z v := by
    change P *ᵥ (G.vec - C *ᵥ (A⁻¹ *ᵥ X.vec)) = G.vec - C *ᵥ (A⁻¹ *ᵥ X.vec)
    rw [Matrix.mulVec_sub, hGfix, projected_mulVec hPC (projected_mulVec hPi hXfix)]
  refine ⟨?_, ?_, hres, projected_mulVec hPQ hres, ?_⟩
  · change ((Sᵀ ⊗ₖ L)ᴴ) = Sᵀ ⊗ₖ L
    have hS : Sᵀᴴ = Sᵀ := (supportMatrix_isHermitian hX.isHermitian).transpose.eq
    have hK : Kᴴ = K := (supportMatrix_isHermitian hPX.isHermitian).eq
    simp only [Matrix.conjTranspose_kronecker, L, Matrix.conjTranspose_one, hS, hK]
  · change (Sᵀ ⊗ₖ L) * (Sᵀ ⊗ₖ L) = Sᵀ ⊗ₖ L
    simp only [← Matrix.mul_kronecker_mul, ← Matrix.transpose_mul, S, L, K,
      supportMatrix_sq, Matrix.mul_one]
  · let T := inverseSqrt A * (A + C) * inverseSqrt A
    have hT : Commute P T := (hPQ.mul_right (hPA.add_right hPC)).mul_right hPQ
    change P * (B⁻¹ • T) = (B⁻¹ • T) * P
    rw [Matrix.mul_smul, Matrix.smul_mul, hT.eq]

end Support

end PetzNormalizedConditionalPencil
