/- GID: D5/S3/Quantum/Divergence/ConditionalPencil/PetzIntegratedConditionalPencil
   generality: G
   mirror-B: D5/B/S3/Quantum/Divergence/ConditionalPencil/PetzIntegratedConditionalPencil
   mirror-E: none(waiver:finite-matrix-proof)
   anchors: []
   utility: none
   digest: The physical partial-trace entropy loss equals the integrated filled-pencil square times the squared path parameter. -/

import D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilTail
import D5.S3.Quantum.Divergence.ForwardHockeyStickIntegral.Supported
import D5.S3.Quantum.Information.StrongSubadditivity.Physlib.ForMathlib.HermitianMat.LogExp

/-!
# Integrated physical conditional pencil remainder

The pointwise filled-pencil expansion integrates on the fixed joint and retained
supports. Positivity of the partial-trace entropy loss on a real segment in
each direction cancels its linear coefficient.
-/

set_option autoImplicit false

noncomputable section

open Matrix MeasureTheory Set
open scoped BigOperators ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator

open PetzFilledConditionalResolvent PetzFilledPencilTail
open D5.S3.Quantum.Information.PartialTraceMutualInformation
open D5.S3.Quantum.Divergence.ConditionalHockeyStickOrthogonalReduction (partialTraceRight_smul)
open D5.S3.Quantum.Divergence.ForwardHockeyStickIntegral.Supported
open D5.S3.Quantum.Recovery.DefectMoments.PetzPhysicalHelstromDensity

open private filledRight_posDef kernelProjection_posSemidef exists_domination
  from D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilTail
open private filledRight_eq_specMap
  from D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledConditionalResolvent
open private kernelProjection_eq_of_same_kernel pencil_affine
  from D5.S3.Quantum.Divergence.ConditionalPencil.PetzFilledPencilRemainder

namespace PetzIntegratedConditionalPencil

private theorem log_filledRight {n : Type*} [Fintype n] [DecidableEq n]
    {P : Matrix n n ℂ} (hP : P.IsHermitian) :
    CFC.log (filledRight hP) = CFC.log P := by
  let A : HermitianMat n ℂ := ⟨P, hP⟩
  have hfill : filledRight hP = (A.cfc filledEigenvalue).mat := by
    rw [filledRight_eq_specMap, HermitianMat.mat_cfc]
    change RHLinalg.specMap hP filledEigenvalue = cfc filledEigenvalue P
    rw [hP.cfc_eq]
    rfl
  rw [hfill]
  change cfc Real.log (A.cfc filledEigenvalue).mat = cfc Real.log A.mat
  rw [← (A.cfc filledEigenvalue).mat_cfc, ← A.mat_cfc]
  rw [← HermitianMat.cfc_comp_apply]
  have he : (fun x => Real.log (filledEigenvalue x)) = Real.log := by
    funext x
    by_cases hx : x = 0 <;> simp [filledEigenvalue, hx]
  rw [he]

variable {a e : Type*} [Fintype a] [DecidableEq a] [Fintype e] [DecidableEq e]

private theorem log_kronecker_one {P : Matrix a a ℂ} (hP : P.IsHermitian) :
    CFC.log (P ⊗ₖ (1 : Matrix e e ℂ)) = CFC.log P ⊗ₖ (1 : Matrix e e ℂ) := by
  let A : HermitianMat a ℂ := ⟨P, hP⟩
  let I : HermitianMat e ℂ := 1
  change cfc Real.log (A.kronecker I).mat = cfc Real.log A.mat ⊗ₖ I.mat
  rw [← (A.kronecker I).mat_cfc, ← A.mat_cfc]
  have hlog : (A.kronecker I).log = A.log.kronecker I := by
    simp [I, HermitianMat.log_kron_with_proj]
  exact congrArg HermitianMat.mat hlog

private def conditionalTraceEntropy (X : Matrix (a × e) (a × e) ℂ) : ℝ :=
  (X * CFC.log X).trace.re -
    (partialTraceRight X * CFC.log (partialTraceRight X)).trace.re

-- The trace contraction from UmegakiReferenceTransport with independent
-- universe levels for the retained and environment index types.
private theorem trace_mul_kronecker_one (X : Matrix (a × e) (a × e) ℂ)
    (P : Matrix a a ℂ) :
    (X * (P ⊗ₖ (1 : Matrix e e ℂ))).trace = (partialTraceRight X * P).trace := by
  rw [← trace_partialTraceRight (X * (P ⊗ₖ (1 : Matrix e e ℂ)))]
  congr 1
  ext i j
  simp only [partialTraceRight, Matrix.mul_apply, Matrix.kronecker_apply,
    Fintype.sum_prod_type, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_mul]

private theorem integral_physical_shift {X : Matrix (a × e) (a × e) ℂ}
    (hX : X.PosSemidef) :
    let Y := filledRight (partialTraceRight_posSemidef hX).isHermitian ⊗ₖ
      (1 : Matrix e e ℂ)
    IntegrableOn (shiftedIntegrand hX.isHermitian Y) (Ioi 0) ∧
      (∫ v in Ioi (0 : ℝ), shiftedIntegrand hX.isHermitian Y v) =
        conditionalTraceEntropy X := by
  intro Y
  have hP := partialTraceRight_posSemidef hX
  have hF := filledRight_posDef hP
  obtain ⟨hi, he⟩ := integral_shiftedIntegrand hX (hF.kronecker (Matrix.PosDef.one (n := e)))
  refine ⟨hi, he.trans ?_⟩
  unfold conditionalTraceEntropy
  rw [mul_sub, Matrix.trace_sub, Complex.sub_re, log_kronecker_one hF.isHermitian,
    log_filledRight hP.isHermitian, trace_mul_kronecker_one]

private def traceLogLoss (U X : Matrix (a × e) (a × e) ℂ) : ℝ :=
  (U * (CFC.log U - CFC.log X)).trace.re -
    (partialTraceRight U *
      (CFC.log (partialTraceRight U) - CFC.log (partialTraceRight X))).trace.re

private def traceLogSlope (X G : Matrix (a × e) (a × e) ℂ) : ℝ :=
  (G * CFC.log X).trace.re -
    (partialTraceRight G * CFC.log (partialTraceRight X)).trace.re

private theorem traceLogLoss_affine (X G : Matrix (a × e) (a × e) ℂ) (t : ℝ) :
    traceLogLoss (X + (t : ℂ) • G) X =
      conditionalTraceEntropy (X + (t : ℂ) • G) - conditionalTraceEntropy X -
        t * traceLogSlope X G := by
  simp only [traceLogLoss, conditionalTraceEntropy, traceLogSlope,
    mul_sub, Matrix.trace_sub, Complex.sub_re]
  have h₁ : ((X + (t : ℂ) • G) * CFC.log X).trace.re =
      (X * CFC.log X).trace.re + t * (G * CFC.log X).trace.re := by
    simp [add_mul, Matrix.trace_add, Matrix.trace_smul, Complex.mul_re]
  have h₂ : (partialTraceRight (X + (t : ℂ) • G) *
      CFC.log (partialTraceRight X)).trace.re =
      (partialTraceRight X * CFC.log (partialTraceRight X)).trace.re +
        t * (partialTraceRight G * CFC.log (partialTraceRight X)).trace.re := by
    simp [partialTraceRight_add, partialTraceRight_smul, add_mul,
      Matrix.trace_add, Matrix.trace_smul, Complex.mul_re]
  rw [h₁, h₂]
  ring

private theorem traceLogLoss_nonneg {U X : Matrix (a × e) (a × e) ℂ}
    (hU : U.PosSemidef) (hX : X.PosSemidef)
    (hjoint : ∀ w, X *ᵥ w = 0 → U *ᵥ w = 0)
    (hretained : ∀ w, partialTraceRight X *ᵥ w = 0 → partialTraceRight U *ᵥ w = 0) :
    0 ≤ traceLogLoss U X := by
  let T : Matrix (a × e) (a × e) ℂ →ₗ[ℂ] Matrix a a ℂ :=
    { toFun := partialTraceRight
      map_add' := partialTraceRight_add
      map_smul' := partialTraceRight_smul }
  have hpos (W : Matrix (a × e) (a × e) ℂ) (hW : W.PosSemidef) : (T W).PosSemidef :=
    partialTraceRight_posSemidef hW
  have htr (W : Matrix (a × e) (a × e) ℂ) : (T W).trace = W.trace :=
    trace_partialTraceRight W
  have he := (relativeEntropyLoss_eq_integral_helstromGapDensity_of_support
    T hpos htr hU hX hjoint hretained).2
  change traceLogLoss U X = _ at he
  rw [he]
  apply setIntegral_nonneg measurableSet_Ioi
  intro v hv
  exact (helstromGapDensity_bounds T (fun W hW => (hpos W hW.posSemidef).nonneg)
    htr hU hX hv).1

private theorem segment_posSemidef {n : Type*}
    {X R : Matrix n n ℂ} (hX : X.PosSemidef) (hR : R.PosSemidef)
    {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (X + (t : ℂ) • (R - X)).PosSemidef := by
  rw [show X + (t : ℂ) • (R - X) = (1 - t) • X + t • R by
    rw [Complex.coe_smul]; module]
  exact (hX.smul (sub_nonneg.mpr ht1)).add (hR.smul ht)

private theorem filled_marginal_affine {X G : Matrix (a × e) (a × e) ℂ} {t : ℝ}
    (hX : X.PosSemidef) (hXt : (X + (t : ℂ) • G).PosSemidef)
    (hker : ∀ u, partialTraceRight X *ᵥ u = 0 ↔
      partialTraceRight (X + (t : ℂ) • G) *ᵥ u = 0) :
    filledRight (partialTraceRight_posSemidef hXt).isHermitian ⊗ₖ (1 : Matrix e e ℂ) =
      filledRight (partialTraceRight_posSemidef hX).isHermitian ⊗ₖ (1 : Matrix e e ℂ) +
        (t : ℂ) • (partialTraceRight G ⊗ₖ (1 : Matrix e e ℂ)) := by
  rw [← Matrix.smul_kronecker, ← Matrix.add_kronecker]
  congr 1
  unfold filledRight
  rw [kernelProjection_eq_of_same_kernel (partialTraceRight_posSemidef hX).isHermitian
    (partialTraceRight_posSemidef hXt).isHermitian hker,
    partialTraceRight_add, partialTraceRight_smul]
  abel

section LinearIntegrand

variable {n : Type*} [Fintype n] [DecidableEq n]

private def linearIntegrand {X : Matrix n n ℂ} (hX : X.IsHermitian)
    (Y G Z : Matrix n n ℂ) (v : ℝ) : ℝ :=
  let y := (pencil Y (filledRight hX) v)⁻¹ *ᵥ X.vec
  RHLinalg.hermForm (pencil Z G v) y +
    2 * (star y ⬝ᵥ residual hX Y G Z v).re - G.trace.re / (1 + v)

private theorem pointwise_expansion {X Y G Z : Matrix n n ℂ} {t v : ℝ}
    (hX : X.PosSemidef) (hY : Y.PosDef)
    (hXt : (X + (t : ℂ) • G).PosSemidef) (hYt : (Y + (t : ℂ) • Z).PosDef)
    (hker : ∀ w, X *ᵥ w = 0 ↔ (X + (t : ℂ) • G) *ᵥ w = 0) (hv : 0 ≤ v) :
    shiftedIntegrand hXt.isHermitian (Y + (t : ℂ) • Z) v -
        shiftedIntegrand hX.isHermitian Y v =
      t * linearIntegrand hX.isHermitian Y G Z v +
        t ^ 2 * squareIntegrand hX.isHermitian Y G Z t v := by
  let y := (pencil Y (filledRight hX.isHermitian) v)⁻¹ *ᵥ X.vec
  let W := Matrix.of (fun i j : n => y (j, i))
  have hW : W.vec = y := by
    funext k
    rcases k with ⟨j, i⟩
    rfl
  let B := G - (Z * W + (v : ℂ) • (W * G))
  have hB : residual hX.isHermitian Y G Z v = B.vec :=
    residual_eq_vec hX.isHermitian Y G Z v
  change _ = t * (RHLinalg.hermForm (pencil Z G v) y +
    2 * (star y ⬝ᵥ residual hX.isHermitian Y G Z v).re - G.trace.re / (1 + v)) +
    t ^ 2 * RHLinalg.hermForm
      (pencil (Y + (t : ℂ) • Z) (X + (t : ℂ) • G + kernelProjection hX.isHermitian) v)⁻¹
      (residual hX.isHermitian Y G Z v)
  rw [hB, ← hW]
  change _ = t * ((star W.vec ⬝ᵥ (pencil Z G v *ᵥ W.vec)).re +
    2 * (star W.vec ⬝ᵥ B.vec).re - G.trace.re / (1 + v)) + _
  rw [pencil_mulVec, Matrix.star_vec_dotProduct_vec, Matrix.star_vec_dotProduct_vec]
  exact PetzFilledPencilRemainder.shiftedIntegrand_sub_eq_square hX hY hXt hYt hker hv

omit [Fintype n] in
private theorem pencil_smul (G Z : Matrix n n ℂ) (k v : ℝ) :
    pencil ((k : ℂ) • Z) ((k : ℂ) • G) v = (k : ℂ) • pencil Z G v := by
  simp only [pencil, Matrix.transpose_smul, Matrix.kronecker_smul, Matrix.smul_kronecker,
    smul_add, smul_smul, mul_comm (v : ℂ) (k : ℂ)]

private theorem linearIntegrand_smul {X : Matrix n n ℂ} (hX : X.IsHermitian)
    (Y G Z : Matrix n n ℂ) (k v : ℝ) :
    linearIntegrand hX Y ((k : ℂ) • G) ((k : ℂ) • Z) v =
      k * linearIntegrand hX Y G Z v := by
  simp only [linearIntegrand, PetzFilledPencilTail.residual, RHLinalg.hermForm, pencil_smul,
    Matrix.vec_smul, Matrix.smul_mulVec, ← smul_sub, dotProduct_smul, Matrix.trace_smul,
    RCLike.re_to_complex,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

end LinearIntegrand

private theorem integrate_expansion {f g l q : ℝ → ℝ} {t : ℝ} (ht : t ≠ 0)
    (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (hq : IntegrableOn q (Ioi 0))
    (he : ∀ v ∈ Ioi (0 : ℝ), f v - g v = t * l v + t ^ 2 * q v) :
    IntegrableOn l (Ioi 0) ∧
      (∫ v in Ioi (0 : ℝ), f v) - (∫ v in Ioi (0 : ℝ), g v) =
        t * (∫ v in Ioi (0 : ℝ), l v) + t ^ 2 * (∫ v in Ioi (0 : ℝ), q v) := by
  have hil : IntegrableOn l (Ioi 0) := by
    refine IntegrableOn.congr_fun (((hf.sub hg).sub (hq.const_mul (t ^ 2))).const_mul t⁻¹)
      (fun v hv => ?_) measurableSet_Ioi
    change t⁻¹ * ((f v - g v) - t ^ 2 * q v) = l v
    rw [he v hv, add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]
  refine ⟨hil, ?_⟩
  rw [← integral_sub hf hg, setIntegral_congr_fun measurableSet_Ioi he,
    integral_add (hil.const_mul t) (hq.const_mul (t ^ 2)), integral_const_mul, integral_const_mul]

private theorem physical_expansion [Nonempty a] [Nonempty e]
    {X R : Matrix (a × e) (a × e) ℂ} (hX : X.PosSemidef) (hR : R.PosSemidef)
    (hSupport : ∀ w, X *ᵥ w = 0 → R *ᵥ w = 0)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    let G := R - X
    let Xt := X + (t : ℂ) • G
    let Y := filledRight (partialTraceRight_posSemidef hX).isHermitian ⊗ₖ
      (1 : Matrix e e ℂ)
    let Z := partialTraceRight G ⊗ₖ (1 : Matrix e e ℂ)
    let l := linearIntegrand hX.isHermitian Y G Z
    let q := squareIntegrand hX.isHermitian Y G Z t
    IntegrableOn q (Ioi 0) ∧ IntegrableOn l (Ioi 0) ∧
      0 ≤ traceLogLoss Xt X ∧
      traceLogLoss Xt X = t * ((∫ v in Ioi (0 : ℝ), l v) - traceLogSlope X G) +
        t ^ 2 * (∫ v in Ioi (0 : ℝ), q v) := by
  intro G Xt Y Z l q
  have hXt : Xt.PosSemidef := segment_posSemidef hX hR ht.le ht1.le
  obtain ⟨hjoint, hretained⟩ := physical_segment_common_kernels hX hR hSupport ht.le ht1
  have hY : Y.PosDef :=
    (filledRight_posDef (partialTraceRight_posSemidef hX)).kronecker Matrix.PosDef.one
  have hYfill := filled_marginal_affine hX hXt hretained
  change _ = Y + (t : ℂ) • Z at hYfill
  have hYt : (Y + (t : ℂ) • Z).PosDef := hYfill ▸
    (filledRight_posDef (partialTraceRight_posSemidef hXt)).kronecker Matrix.PosDef.one
  obtain ⟨_, _, _, _, _, _, hq⟩ := physical_squareIntegrand hX hR hSupport (sub_pos.mpr ht1)
  have hiq : IntegrableOn q (Ioi 0) := hq t ht.le le_rfl
  obtain ⟨hiX, heX⟩ := integral_physical_shift hX
  obtain ⟨hiXt, heXt⟩ := integral_physical_shift hXt
  change IntegrableOn (shiftedIntegrand hXt.isHermitian
    (filledRight (partialTraceRight_posSemidef hXt).isHermitian ⊗ₖ (1 : Matrix e e ℂ))) _ at hiXt
  rw [hYfill] at hiXt heXt
  have hp := fun v (hv : v ∈ Ioi (0 : ℝ)) =>
    pointwise_expansion hX hY hXt hYt hjoint (mem_Ioi.mp hv).le
  obtain ⟨hil, hEq⟩ := integrate_expansion ht.ne' hiXt hiX hiq hp
  rw [heXt, heX] at hEq
  refine ⟨hiq, hil, traceLogLoss_nonneg hXt hX (fun w => (hjoint w).mp)
    (fun w => (hretained w).mp), ?_⟩
  change traceLogLoss (X + (t : ℂ) • G) X = _
  rw [traceLogLoss_affine, hEq]
  ring

private theorem squareIntegrand_le_two {n : Type*} [Fintype n] [DecidableEq n]
    {X Y G Z : Matrix n n ℂ} (hX : X.PosSemidef) (hY : Y.PosDef)
    (hL : (Y + Z).PosSemidef) (hR : (filledRight hX.isHermitian + G).PosSemidef)
    {t v : ℝ} (ht : 0 ≤ t) (ht₂ : t ≤ 1 / 2) (hv : 0 ≤ v) :
    squareIntegrand hX.isHermitian Y G Z t v ≤
      2 * squareIntegrand hX.isHermitian Y G Z 0 v := by
  let A := pencil Y (filledRight hX.isHermitian) v
  let E := pencil (Y + Z) (filledRight hX.isHermitian + G) v
  let D := pencil (Y + (t : ℂ) • Z) (X + (t : ℂ) • G + kernelProjection hX.isHermitian) v
  have hA : A.PosDef := pencil_posDef hX hY hv
  have hE : E.PosSemidef := by
    unfold E pencil
    rw [Complex.coe_smul]
    exact (Matrix.PosSemidef.one.kronecker hL).add
      ((hR.transpose.kronecker Matrix.PosSemidef.one).smul hv)
  have hD : D = (1 - t) • A + t • E := by
    unfold D
    rw [show X + (t : ℂ) • G + kernelProjection hX.isHermitian =
        filledRight hX.isHermitian + (t : ℂ) • G by unfold filledRight; abel]
    rw [pencil_affine]
    have hEeq : E = A + pencil Z G v := by
      simpa only [Complex.ofReal_one, one_smul] using
        pencil_affine Y Z (filledRight hX.isHermitian) G 1 v
    rw [hEeq, Complex.coe_smul]
    change A + t • pencil Z G v = _
    module
  have hhalf : ((1 / 2 : ℝ) • A).PosDef := hA.smul (by norm_num)
  have hfloor : (1 / 2 : ℝ) • A ≤ D := by
    rw [hD]
    exact (smul_le_smul_of_nonneg_right (by linarith) hA.posSemidef.nonneg).trans
      (le_add_of_nonneg_right (hE.smul ht).nonneg)
  let Ah : HermitianMat (n × n) ℂ := ⟨(1 / 2 : ℝ) • A, hhalf.isHermitian⟩
  let Dh : HermitianMat (n × n) ℂ := ⟨D, by
    rw [hD]
    exact ((hA.posSemidef.smul (by linarith)).add (hE.smul ht)).isHermitian⟩
  have hle : D⁻¹ ≤ ((1 / 2 : ℝ) • A)⁻¹ := by
    have hd : Ah ≤ Dh := HermitianMat.le_iff.mpr (Matrix.le_iff.mp hfloor)
    exact Matrix.le_iff.mpr (HermitianMat.le_iff.mp (HermitianMat.inv_antitone hhalf hd))
  let k : ℂˣ := Units.mk0 (1 / 2 : ℂ) (by norm_num)
  have hinv : ((1 / 2 : ℝ) • A)⁻¹ = (2 : ℂ) • A⁻¹ := by
    have h := Matrix.inv_smul' (A := A) k ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
    change ((k : ℂ) • A)⁻¹ = ((k⁻¹ : ℂˣ) : ℂ) • A⁻¹ at h
    have hk : (k : ℂ) = (1 / 2 : ℂ) := rfl
    have hk' : ((k⁻¹ : ℂˣ) : ℂ) = 2 := by
      rw [Units.val_inv_eq_inv_val, hk]
      norm_num
    rw [hk, hk'] at h
    rw [← Complex.coe_smul]
    simpa using h
  rw [hinv] at hle
  let b := residual hX.isHermitian Y G Z v
  have hform := RHLinalg.hermForm_nonneg_of_posSemidef (Matrix.le_iff.mp hle) b
  rw [RHLinalg.hermForm_sub, sub_nonneg] at hform
  have hsmul : RHLinalg.hermForm ((2 : ℂ) • A⁻¹) b = 2 * RHLinalg.hermForm A⁻¹ b := by
    simp [RHLinalg.hermForm, Matrix.smul_mulVec, dotProduct_smul]
  rw [hsmul] at hform
  simp only [squareIntegrand, Complex.ofReal_zero, zero_smul, add_zero]
  change RHLinalg.hermForm D⁻¹ b ≤ 2 * RHLinalg.hermForm A⁻¹ b
  exact hform

private theorem coefficient_nonneg {c M : ℝ}
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 → -c ≤ t * M) : 0 ≤ c := by
  by_contra! hc
  let t : ℝ := min (1 / 2) (-c / (2 * (|M| + 1)))
  have ht : 0 < t := lt_min (by norm_num) (div_pos (neg_pos.mpr hc) (by positivity))
  have ht₂ : t ≤ 1 / 2 := min_le_left _ _
  have hb : t * (2 * (|M| + 1)) ≤ -c :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hM : t * M ≤ t * |M| := mul_le_mul_of_nonneg_left (le_abs_self M) ht.le
  nlinarith [h t ht ht₂, mul_pos ht (show (0 : ℝ) < 1 by norm_num)]

private def defectCoefficient {X : Matrix (a × e) (a × e) ℂ} (hX : X.IsHermitian)
    (Y G : Matrix (a × e) (a × e) ℂ) : ℝ :=
  (∫ v in Ioi (0 : ℝ), linearIntegrand hX Y G
    (partialTraceRight G ⊗ₖ (1 : Matrix e e ℂ)) v) - traceLogSlope X G

private theorem defectCoefficient_smul {X : Matrix (a × e) (a × e) ℂ} (hX : X.IsHermitian)
    (Y G : Matrix (a × e) (a × e) ℂ) (k : ℝ) :
    defectCoefficient hX Y ((k : ℂ) • G) = k * defectCoefficient hX Y G := by
  simp only [defectCoefficient, partialTraceRight_smul, Matrix.smul_kronecker,
    linearIntegrand_smul, integral_const_mul, traceLogSlope, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

private theorem defectCoefficient_nonneg [Nonempty a] [Nonempty e]
    {X R : Matrix (a × e) (a × e) ℂ} (hX : X.PosSemidef) (hR : R.PosSemidef)
    (hSupport : ∀ w, X *ᵥ w = 0 → R *ᵥ w = 0) :
    let Y := filledRight (partialTraceRight_posSemidef hX).isHermitian ⊗ₖ
      (1 : Matrix e e ℂ)
    0 ≤ defectCoefficient hX.isHermitian Y (R - X) := by
  intro Y
  let G := R - X
  let Z := partialTraceRight G ⊗ₖ (1 : Matrix e e ℂ)
  let Q := squareIntegrand hX.isHermitian Y G Z
  have hP := partialTraceRight_posSemidef hX
  have hY : Y.PosDef := (filledRight_posDef hP).kronecker Matrix.PosDef.one
  have hL : (Y + Z).PosSemidef := by
    change ((partialTraceRight X + kernelProjection hP.isHermitian) ⊗ₖ (1 : Matrix e e ℂ) +
      partialTraceRight (R - X) ⊗ₖ (1 : Matrix e e ℂ)).PosSemidef
    rw [← Matrix.add_kronecker, add_right_comm, ← partialTraceRight_add,
      show X + (R - X) = R by abel]
    exact ((partialTraceRight_posSemidef hR).add (kernelProjection_posSemidef _)).kronecker
      Matrix.PosSemidef.one
  have hE : (filledRight hX.isHermitian + G).PosSemidef := by
    change (X + kernelProjection hX.isHermitian + (R - X)).PosSemidef
    rw [add_right_comm, show X + (R - X) = R by abel]
    exact hR.add (kernelProjection_posSemidef _)
  obtain ⟨_, _, _, _, _, _, hi⟩ :=
    physical_squareIntegrand hX hR hSupport (δ := 1 / 2) (by norm_num)
  have hi₀ : IntegrableOn (Q 0) (Ioi 0) := hi 0 le_rfl (by norm_num)
  apply coefficient_nonneg (M := 2 * (∫ v in Ioi (0 : ℝ), Q 0 v))
  intro t ht ht₂
  obtain ⟨hiq, _, hnonneg, heq⟩ := physical_expansion hX hR hSupport ht (by linarith)
  change traceLogLoss (X + (t : ℂ) • G) X =
    t * defectCoefficient hX.isHermitian Y G + t ^ 2 * (∫ v in Ioi (0 : ℝ), Q t v) at heq
  have hle : (∫ v in Ioi (0 : ℝ), Q t v) ≤ 2 * (∫ v in Ioi (0 : ℝ), Q 0 v) := by
    rw [← integral_const_mul]
    exact integral_mono_ae hiq (hi₀.const_mul 2) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      exact squareIntegrand_le_two hX hY hL hE ht.le ht₂ (mem_Ioi.mp hv).le)
  have hs : 0 ≤ t * (defectCoefficient hX.isHermitian Y G + t *
      (∫ v in Ioi (0 : ℝ), Q t v)) := by
    rw [mul_add, ← mul_assoc, ← pow_two, ← heq]
    exact hnonneg
  have hc := nonneg_of_mul_nonneg_right hs ht
  have hle' := mul_le_mul_of_nonneg_left hle ht.le
  linarith

private theorem defectCoefficient_eq_zero [Nonempty a] [Nonempty e]
    {X R : Matrix (a × e) (a × e) ℂ} (hX : X.PosSemidef) (hR : R.PosSemidef)
    (hSupport : ∀ w, X *ᵥ w = 0 → R *ᵥ w = 0) :
    let Y := filledRight (partialTraceRight_posSemidef hX).isHermitian ⊗ₖ
      (1 : Matrix e e ℂ)
    defectCoefficient hX.isHermitian Y (R - X) = 0 := by
  intro Y
  obtain ⟨B, hB⟩ := exists_domination hX hR hSupport
  let ε : ℝ := (max B 1 + 1)⁻¹
  have hε : 0 < ε := inv_pos.mpr (by have := le_max_right B (1 : ℝ); linarith)
  have hεB : ε * B ≤ 1 := by
    dsimp only [ε]
    rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ (inv_pos.mp hε), one_mul]
    linarith [le_max_left B (1 : ℝ)]
  have hdom : ε • R ≤ X := by
    calc
      ε • R ≤ ε • (B • X) := smul_le_smul_of_nonneg_left hB hε.le
      _ = (ε * B) • X := smul_smul _ _ _
      _ ≤ X := by simpa only [one_smul] using smul_le_smul_of_nonneg_right hεB hX.nonneg
  let R' := X + ((-ε : ℝ) : ℂ) • (R - X)
  have hR' : R'.PosSemidef := by
    have he : R' = (X - ε • R) + ε • X := by
      dsimp only [R']
      rw [Complex.coe_smul]
      module
    rw [he]
    exact (Matrix.le_iff.mp hdom).add (hX.smul hε.le)
  have hSupport' : ∀ w, X *ᵥ w = 0 → R' *ᵥ w = 0 := by
    intro w hw
    simp only [R', Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
      hw, hSupport w hw, sub_self, smul_zero, add_zero]
  have hc := defectCoefficient_nonneg hX hR hSupport
  have hc' := defectCoefficient_nonneg hX hR' hSupport'
  change 0 ≤ defectCoefficient hX.isHermitian Y (R - X) at hc
  change 0 ≤ defectCoefficient hX.isHermitian Y (R' - X) at hc'
  have he : R' - X = ((-ε : ℝ) : ℂ) • (R - X) := by
    dsimp only [R']
    abel
  rw [he, defectCoefficient_smul] at hc'
  exact le_antisymm (nonpos_of_mul_nonneg_right hc' (neg_lt_zero.mpr hε)) hc

/-- The finite Umegaki loss under the physical partial trace, divided by
the squared path parameter, is the integral of the filled inverse square.
The endpoint and either reference may be singular. -/
theorem partialTraceRight_loss_div_sq_eq_integral
    {X R : Matrix (a × e) (a × e) ℂ} (hX : X.PosSemidef) (hR : R.PosSemidef)
    (hSupport : ∀ w, X *ᵥ w = 0 → R *ᵥ w = 0)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    let G := R - X
    let Xt := X + (t : ℂ) • G
    let Y := filledRight (partialTraceRight_posSemidef hX).isHermitian ⊗ₖ
      (1 : Matrix e e ℂ)
    let Z := partialTraceRight G ⊗ₖ (1 : Matrix e e ℂ)
    let q := squareIntegrand hX.isHermitian Y G Z t
    IntegrableOn q (Ioi 0) ∧
    ((Xt * (CFC.log Xt - CFC.log X)).trace.re -
      (partialTraceRight Xt *
        (CFC.log (partialTraceRight Xt) - CFC.log (partialTraceRight X))).trace.re) / t ^ 2 =
      ∫ v in Ioi (0 : ℝ), q v := by
  intro G Xt Y Z q
  change IntegrableOn q (Ioi 0) ∧ traceLogLoss Xt X / t ^ 2 = _
  rcases isEmpty_or_nonempty a with ha | ha
  · have hq : q = fun _ => 0 := by
      funext v
      simp [q, squareIntegrand, RHLinalg.hermForm, dotProduct]
    simp [hq, traceLogLoss, Matrix.trace]
  rcases isEmpty_or_nonempty e with he | he
  · have hz (W : Matrix (a × e) (a × e) ℂ) : partialTraceRight W = 0 := by
      ext i j
      simp [partialTraceRight]
    have hq : q = fun _ => 0 := by
      funext v
      simp [q, squareIntegrand, RHLinalg.hermForm, dotProduct]
    simp [hq, traceLogLoss, Matrix.trace, hz]
  obtain ⟨hiq, _, _, h⟩ := physical_expansion hX hR hSupport ht ht1
  change traceLogLoss Xt X =
    t * defectCoefficient hX.isHermitian Y G + t ^ 2 * (∫ v in Ioi (0 : ℝ), q v) at h
  have hc : defectCoefficient hX.isHermitian Y G = 0 :=
    defectCoefficient_eq_zero hX hR hSupport
  refine ⟨hiq, ?_⟩
  rw [h, hc, mul_zero, zero_add, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ ht.ne')]

end PetzIntegratedConditionalPencil
