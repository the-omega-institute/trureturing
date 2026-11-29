/- GID: D5/S3/Quantum/Analysis/Wigner/MomentumCommutator
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/Wigner/MomentumCommutator
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The weak one-mode momentum commutator for Schwartz position kernels. -/

import D5.S3.Quantum.Analysis.Wigner.MomentumTransform
import OmegaBuild.Commands

/-! # The momentum commutator on the Schwartz core -/

compile_only_with_mathlib

set_option autoImplicit false

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure NullConeGravity
open scoped ComplexConjugate InnerProductSpace LineDeriv SchwartzMap

namespace D5.S3.Quantum.Analysis.Wigner

local notation "μ" => (volume : Measure ℝ)
local notation "μ₂" => (Measure.prod (volume : Measure ℝ) volume)

private theorem kernel_memLp (K : 𝓢(ℝ × ℝ, ℂ)) :
    MemLp (K : ℝ × ℝ → ℂ) 2 μ₂ := K.memLp 2 volume

/-- Schrödinger momentum on a Schwartz test vector in units with ℏ = 1. -/
def momentumTest (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) := -Complex.I • (∂_{(1 : ℝ)} f)

private def fixedRow (K : 𝓢(ℝ × ℝ, ℂ)) (x : ℝ) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ
    (show Function.HasTemperateGrowth (fun y : ℝ => (x, y)) by
      have h := (ContinuousLinearMap.inr ℝ ℝ ℝ).hasTemperateGrowth.add
        (Function.HasTemperateGrowth.const (x, 0))
      convert h using 1
      funext y
      simp)
    (show AntilipschitzWith 1 (fun y : ℝ => (x, y)) from
      Isometry.antilipschitzWith (by intro a b; simp [Prod.edist_eq])) K

private def fixedColumn (K : 𝓢(ℝ × ℝ, ℂ)) (y : ℝ) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ
    (show Function.HasTemperateGrowth (fun x : ℝ => (x, y)) by
      have h := (ContinuousLinearMap.inl ℝ ℝ ℝ).hasTemperateGrowth.add
        (Function.HasTemperateGrowth.const (0, y))
      convert h using 1
      funext x
      simp)
    (show AntilipschitzWith 1 (fun x : ℝ => (x, y)) from
      Isometry.antilipschitzWith (by intro a b; simp [Prod.edist_eq])) K

private theorem row_derivative (K : 𝓢(ℝ × ℝ, ℂ)) (x y : ℝ) :
    deriv (fixedRow K x) y = (∂_{((0 : ℝ), (1 : ℝ))} K : 𝓢(ℝ × ℝ, ℂ)) (x, y) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have h : HasDerivAt (fun y : ℝ => (x, y)) (0, 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact ((K.hasFDerivAt (x, y)).comp_hasDerivAt y h).deriv

private theorem col_derivative (K : 𝓢(ℝ × ℝ, ℂ)) (x y : ℝ) :
    deriv (fixedColumn K y) x = (∂_{((1 : ℝ), (0 : ℝ))} K : 𝓢(ℝ × ℝ, ℂ)) (x, y) := by
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have h : HasDerivAt (fun x : ℝ => (x, y)) (1, 0) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact ((K.hasFDerivAt (x, y)).comp_hasDerivAt x h).deriv

private theorem test_pair_integrable (f g : 𝓢(ℝ, ℂ)) (K : 𝓢(ℝ × ℝ, ℂ)) :
    Integrable (fun xy : ℝ × ℝ => conj (f xy.1) * K xy * g xy.2) μ₂ := by
  have hf := (memLp_two_iff_integrable_sq_norm (f.memLp 2 μ).aestronglyMeasurable).1
    (f.memLp 2 μ)
  have hg := (memLp_two_iff_integrable_sq_norm (g.memLp 2 μ).aestronglyMeasurable).1
    (g.memLp 2 μ)
  have hfg : MemLp (fun xy : ℝ × ℝ => conj (f xy.1) * g xy.2) 2 μ₂ := by
    have hm : Continuous (fun xy : ℝ × ℝ => conj (f xy.1) * g xy.2) :=
      (Complex.continuous_conj.comp (f.continuous.comp continuous_fst)).mul
        (g.continuous.comp continuous_snd)
    refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 ?_
    simpa only [norm_mul, Complex.norm_conj, mul_pow] using hf.mul_prod hg
  convert (kernel_memLp K).integrable_mul hfg using 1
  funext xy
  simp only [Pi.mul_apply]
  ring

private theorem test_pair (f g : 𝓢(ℝ, ℂ)) (K : 𝓢(ℝ × ℝ, ℂ)) :
    ⟪f.toLp 2 μ, integralKernelOp μ K (kernel_memLp K) (g.toLp 2 μ)⟫_ℂ =
      ∫ xy : ℝ × ℝ, conj (f xy.1) * K xy * g xy.2 ∂μ₂ := by
  rw [integralKernelOp_inner]
  apply integral_congr_ae
  have h₁ : QuasiMeasurePreserving (Prod.fst : ℝ × ℝ → ℝ) μ₂ μ := quasiMeasurePreserving_fst
  have h₂ : QuasiMeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) μ₂ μ := quasiMeasurePreserving_snd
  filter_upwards [h₁.ae (f.memLp 2 μ).coeFn_toLp, h₂.ae (g.memLp 2 μ).coeFn_toLp]
    with xy hx hy
  change (f.toLp 2 μ) xy.1 = f xy.1 at hx
  change (g.toLp 2 μ) xy.2 = g xy.2 at hy
  rw [hx, hy]

private theorem left_derivative_integral (K : 𝓢(ℝ × ℝ, ℂ)) (f g : 𝓢(ℝ, ℂ)) :
    (∫ xy : ℝ × ℝ, conj ((∂_{(1 : ℝ)} f : 𝓢(ℝ, ℂ)) xy.1) * K xy * g xy.2 ∂μ₂) =
      -(∫ xy : ℝ × ℝ, conj (f xy.1) *
        (∂_{((1 : ℝ), (0 : ℝ))} K : 𝓢(ℝ × ℝ, ℂ)) xy * g xy.2 ∂μ₂) := by
  let A : 𝓢(ℝ × ℝ, ℂ) := ∂_{((1 : ℝ), (0 : ℝ))} K
  rw [integral_prod_symm _ (test_pair_integrable (∂_{(1 : ℝ)} f) g K),
    integral_prod_symm _ (test_pair_integrable f g A), ← integral_neg]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    dsimp only
    rw [integral_mul_const, integral_mul_const, ← neg_mul]
    have h := SchwartzMap.integral_bilinear_deriv_right_eq_neg_left f (fixedColumn K y)
      ((ContinuousLinearMap.mul ℝ ℂ).comp Complex.conjCLE.toContinuousLinearMap)
    simp only [ContinuousLinearMap.comp_apply, col_derivative] at h
    have h' : (∫ x : ℝ, conj (deriv f x) * K (x, y)) =
        -(∫ x : ℝ, conj (f x) * A (x, y)) := by
      change (∫ x : ℝ, conj (f x) * A (x, y)) =
        -(∫ x : ℝ, conj (deriv f x) * K (x, y)) at h
      simpa only [neg_neg] using (congrArg Neg.neg h).symm
    simp_rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv, h']

/-- Momentum's commutator with a Schwartz kernel is the integral operator for
minus i times the derivative in direction (1, 1), in the weak pairing on the Schwartz core. -/
theorem momentum_commutator_kernel (K : 𝓢(ℝ × ℝ, ℂ)) (f g : 𝓢(ℝ, ℂ)) :
    let T := integralKernelOp μ K (kernel_memLp K)
    let D : 𝓢(ℝ × ℝ, ℂ) := -Complex.I • (∂_{((1 : ℝ), (1 : ℝ))} K)
    let C := integralKernelOp μ D (kernel_memLp D)
    ⟪f.toLp 2 μ, C (g.toLp 2 μ)⟫_ℂ =
      ⟪(momentumTest f).toLp 2 μ, T (g.toLp 2 μ)⟫_ℂ -
        ⟪f.toLp 2 μ, T ((momentumTest g).toLp 2 μ)⟫_ℂ := by
  dsimp only
  rw [test_pair, test_pair, test_pair]
  let A : 𝓢(ℝ × ℝ, ℂ) := ∂_{((1 : ℝ), (0 : ℝ))} K
  let B : 𝓢(ℝ × ℝ, ℂ) := ∂_{((0 : ℝ), (1 : ℝ))} K
  have hA : (∫ xy : ℝ × ℝ, conj (momentumTest f xy.1) * K xy * g xy.2 ∂μ₂) =
      -Complex.I * ∫ xy : ℝ × ℝ, conj (f xy.1) * A xy * g xy.2 ∂μ₂ := by
    have h := left_derivative_integral K f g
    simp only [momentumTest, _root_.smul_apply, smul_eq_mul,
      map_mul, map_neg, Complex.conj_I, neg_neg]
    simp_rw [mul_assoc (Complex.I : ℂ)]
    rw [integral_const_mul, h]
    ring
  have hB : (∫ xy : ℝ × ℝ, conj (f xy.1) * K xy * momentumTest g xy.2 ∂μ₂) =
      Complex.I * ∫ xy : ℝ × ℝ, conj (f xy.1) * B xy * g xy.2 ∂μ₂ := by
    rw [integral_prod _ (test_pair_integrable f (momentumTest g) K),
      integral_prod _ (test_pair_integrable f g B), ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      dsimp only
      simp_rw [mul_assoc (conj (f x))]
      rw [integral_const_mul, integral_const_mul]
      have h := SchwartzMap.integral_mul_deriv_eq_neg_deriv_mul (fixedRow K x) g
      change (∫ y : ℝ, K (x, y) * deriv g y) = _ at h
      simp only [row_derivative] at h
      change (∫ y : ℝ, K (x, y) * deriv g y) = -(∫ y : ℝ, B (x, y) * g y) at h
      have he (y : ℝ) : K (x, y) * momentumTest g y =
          -Complex.I * (K (x, y) * deriv g y) := by
        simp only [momentumTest, _root_.smul_apply, smul_eq_mul,
          SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_apply_one_eq_deriv]
        ring
      simp_rw [he]
      rw [integral_const_mul, h]
      ring
  rw [hA, hB, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((test_pair_integrable f g A).const_mul _)
      ((test_pair_integrable f g B).const_mul _)]
  apply integral_congr_ae
  exact Eventually.of_forall fun xy => by
    simp only [A, B, _root_.smul_apply, smul_eq_mul, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    have hv : ((1 : ℝ), (1 : ℝ)) = ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
      ext <;> norm_num
    rw [hv, map_add]
    ring

/-- The one-mode oscillator Hamiltonian acting on a Schwartz vector. -/
def oscillatorTest (f : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  (1 / 2 : ℝ) • (SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => x ^ 2) f -
     ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} f))

/-- The oscillator Hamiltonian applied to the output variable of a Schwartz kernel. -/
def oscillatorKernel (K : 𝓢(ℝ × ℝ, ℂ)) : 𝓢(ℝ × ℝ, ℂ) :=
  (1 / 2 : ℝ) • (SchwartzMap.smulLeftCLM ℂ (fun xy : ℝ × ℝ => xy.1 ^ 2) K -
    ∂_{((1 : ℝ), (0 : ℝ))} (∂_{((1 : ℝ), (0 : ℝ))} K))

/-- The oscillator differential expression in the output variable is transferred to
the left Schwartz test by integration by parts. -/
theorem oscillator_kernel_pair (K : 𝓢(ℝ × ℝ, ℂ)) (f g : 𝓢(ℝ, ℂ)) :
    let T := integralKernelOp μ K (kernel_memLp K)
    let A := integralKernelOp μ (oscillatorKernel K) (kernel_memLp (oscillatorKernel K))
    ⟪f.toLp 2 μ, A (g.toLp 2 μ)⟫_ℂ = ⟪(oscillatorTest f).toLp 2 μ, T (g.toLp 2 μ)⟫_ℂ := by
  dsimp only
  rw [test_pair, test_pair]
  let XK := SchwartzMap.smulLeftCLM ℂ (fun xy : ℝ × ℝ => xy.1 ^ 2) K
  let DK : 𝓢(ℝ × ℝ, ℂ) := ∂_{((1 : ℝ), (0 : ℝ))} (∂_{((1 : ℝ), (0 : ℝ))} K)
  let Xf := SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => x ^ 2) f
  let Df : 𝓢(ℝ, ℂ) := ∂_{(1 : ℝ)} (∂_{(1 : ℝ)} f)
  have hX : (∫ xy : ℝ × ℝ, conj (f xy.1) * XK xy * g xy.2 ∂μ₂) =
      ∫ xy : ℝ × ℝ, conj (Xf xy.1) * K xy * g xy.2 ∂μ₂ := by
    apply integral_congr_ae
    exact Eventually.of_forall fun xy => by
      have hf : (fun x : ℝ => x ^ 2).HasTemperateGrowth :=
        (ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth.pow 2
      have hK : (fun xy : ℝ × ℝ => xy.1 ^ 2).HasTemperateGrowth :=
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasTemperateGrowth.pow 2
      simp only [XK, Xf, SchwartzMap.smulLeftCLM_apply_apply hf,
        SchwartzMap.smulLeftCLM_apply_apply hK, Complex.real_smul, map_mul, Complex.conj_ofReal]
      ring
  have hD : (∫ xy : ℝ × ℝ, conj (f xy.1) * DK xy * g xy.2 ∂μ₂) =
      ∫ xy : ℝ × ℝ, conj (Df xy.1) * K xy * g xy.2 ∂μ₂ := by
    have h₁ := left_derivative_integral K (∂_{(1 : ℝ)} f) g
    have h₂ := left_derivative_integral (∂_{((1 : ℝ), (0 : ℝ))} K) f g
    rw [h₂, neg_neg] at h₁
    exact h₁.symm
  have hL : (∫ xy : ℝ × ℝ, conj (f xy.1) * oscillatorKernel K xy * g xy.2 ∂μ₂) =
      (1 / 2 : ℂ) * ((∫ xy : ℝ × ℝ, conj (f xy.1) * XK xy * g xy.2 ∂μ₂) -
        ∫ xy : ℝ × ℝ, conj (f xy.1) * DK xy * g xy.2 ∂μ₂) := by
    rw [← integral_sub (test_pair_integrable f g XK) (test_pair_integrable f g DK),
      ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun xy => by
      simp only [oscillatorKernel, _root_.smul_apply, _root_.sub_apply, Complex.real_smul,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, XK, DK]
      ring
  have hR : (∫ xy : ℝ × ℝ, conj (oscillatorTest f xy.1) * K xy * g xy.2 ∂μ₂) =
      (1 / 2 : ℂ) * ((∫ xy : ℝ × ℝ, conj (Xf xy.1) * K xy * g xy.2 ∂μ₂) -
        ∫ xy : ℝ × ℝ, conj (Df xy.1) * K xy * g xy.2 ∂μ₂) := by
    rw [← integral_sub (test_pair_integrable Xf g K) (test_pair_integrable Df g K),
      ← integral_const_mul]
    apply integral_congr_ae
    exact Eventually.of_forall fun xy => by
      simp only [oscillatorTest, _root_.smul_apply, _root_.sub_apply, Complex.real_smul,
        map_mul, map_sub, Complex.conj_ofReal, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat, map_div₀, map_ofNat, map_one, Xf, Df]
      ring
  rw [hL, hR, hX, hD]

end D5.S3.Quantum.Analysis.Wigner
