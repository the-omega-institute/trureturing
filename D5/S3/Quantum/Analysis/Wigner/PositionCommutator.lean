/- GID: D5/S3/Quantum/Analysis/Wigner/PositionCommutator
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/Wigner/PositionCommutator
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Weak position commutators and the momentum derivative of the Wigner transform. -/

import D5.S3.Quantum.Analysis.Wigner.KernelPlancherel
import OmegaBuild.Commands

/-! # The position commutator in the real Wigner quadratures -/

compile_only_with_mathlib

set_option autoImplicit false

noncomputable section

open MeasureTheory MeasureTheory.Measure NullConeGravity HilbertSchmidt
open scoped ComplexConjugate FourierTransform InnerProductSpace LineDeriv SchwartzMap

namespace D5.S3.Quantum.Analysis.Wigner

local notation "μ" => (volume : Measure ℝ)
local notation "μ₂" => (Measure.prod (volume : Measure ℝ) volume)
local notation "Position" => Lp ℂ 2 μ

/-- The position multiplication form on vectors with finite second position moment. -/
def positionMul (f : Position)
    (hf : MemLp (fun x : ℝ => (x : ℂ) * f x) 2 μ) : Position :=
  hf.toLp _

/-- The weak commutator with position, expressed by the actual position multiplication inputs. -/
theorem position_commutator_kernel {K : ℝ × ℝ → ℂ} (hK : MemLp K 2 μ₂)
    (hQ : MemLp (fun xy : ℝ × ℝ => ((xy.1 - xy.2 : ℝ) : ℂ) * K xy) 2 μ₂)
    (f g : Position) (hf : MemLp (fun x : ℝ => (x : ℂ) * f x) 2 μ)
    (hg : MemLp (fun x : ℝ => (x : ℂ) * g x) 2 μ) :
    let T := integralKernelOp μ K hK
    let C := integralKernelOp μ _ hQ
    ⟪f, C g⟫_ℂ = ⟪positionMul f hf, T g⟫_ℂ - ⟪f, T (positionMul g hg)⟫_ℂ := by
  dsimp only
  rw [integralKernelOp_inner, integralKernelOp_inner, integralKernelOp_inner]
  have integrable_pair (u v : Position) :
      Integrable (fun xy : ℝ × ℝ => conj (u xy.1) * K xy * v xy.2) μ₂ := by
    have hu := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)
    have hv := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).1 (Lp.memLp v)
    have hm : MemLp (fun xy : ℝ × ℝ => conj (u xy.1) * v xy.2) 2 μ₂ := by
      apply (memLp_two_iff_integrable_sq_norm
        ((Lp.memLp u).star.aestronglyMeasurable.comp_fst.mul
          (Lp.aestronglyMeasurable v).comp_snd)).2
      simpa only [Pi.mul_apply, Pi.star_apply, norm_mul, norm_star, mul_pow] using hu.mul_prod hv
    convert hK.integrable_mul hm using 1
    funext xy
    simp only [Pi.mul_apply]
    ring
  rw [← integral_sub (integrable_pair (positionMul f hf) g)
    (integrable_pair f (positionMul g hg))]
  apply integral_congr_ae
  have hF : ∀ᵐ xy : ℝ × ℝ ∂μ₂, positionMul f hf xy.1 = (xy.1 : ℂ) * f xy.1 :=
    (quasiMeasurePreserving_fst (ν := μ)).ae hf.coeFn_toLp
  have hs : QuasiMeasurePreserving (Prod.snd : ℝ × ℝ → ℝ) μ₂ μ := quasiMeasurePreserving_snd
  have hG : ∀ᵐ xy : ℝ × ℝ ∂μ₂, positionMul g hg xy.2 = (xy.2 : ℂ) * g xy.2 :=
    hs.ae hg.coeFn_toLp
  filter_upwards [hF, hG] with xy hx hy
  rw [hx, hy]
  simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_sub]
  ring

private def relativeCoordinate (S : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun u : ℝ => inner ℝ u 1) S

private theorem relativeCoordinate_section (K : ℝ × ℝ → ℂ) (q : ℝ) (S : 𝓢(ℝ, ℂ))
    (hS : ∀ u, S u = K (q - u / 2, q + u / 2)) (u : ℝ) :
    (-relativeCoordinate S : 𝓢(ℝ, ℂ)) u =
      (((q - u / 2) - (q + u / 2) : ℝ) : ℂ) * K (q - u / 2, q + u / 2) := by
  have hm : (fun u : ℝ => inner ℝ u 1).HasTemperateGrowth :=
    ((innerSL ℝ).flip (1 : ℝ)).hasTemperateGrowth
  simp only [relativeCoordinate, _root_.neg_apply, SchwartzMap.smulLeftCLM_apply_apply hm, hS]
  have he : q - u / 2 - (q + u / 2) = -u := by ring
  rw [he]
  simp [RCLike.inner_apply]

/-- The transform of the position-commutator kernel is i times the momentum derivative. -/
theorem wigner_position_derivative (K : ℝ × ℝ → ℂ) (q p : ℝ) (S : 𝓢(ℝ, ℂ))
    (hS : ∀ u, S u = K (q - u / 2, q + u / 2)) :
    wigner (fun xy : ℝ × ℝ => ((xy.1 - xy.2 : ℝ) : ℂ) * K xy) (q, p) =
      Complex.I * deriv (fun v : ℝ => wigner K (q, v)) p := by
  let Q : ℝ × ℝ → ℂ := fun xy => ((xy.1 - xy.2 : ℝ) : ℂ) * K xy
  let M := relativeCoordinate S
  have hM (u : ℝ) : (-M : 𝓢(ℝ, ℂ)) u = Q (q - u / 2, q + u / 2) :=
    relativeCoordinate_section K q S hS u
  let J : ℝ := 2 * Real.pi
  have hJ : J ≠ 0 := by dsimp [J]; positivity
  let F : 𝓢(ℝ, ℂ) := 𝓕⁻ S
  have hfun : (fun v : ℝ => wigner K (q, v)) =
      fun v => ((J : ℂ)⁻¹) * F (v / J) := by
    funext v
    simpa only [J, F, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      wigner_section_transform K q v S hS
  have hquot : HasDerivAt (fun v : ℝ => v / J) J⁻¹ p := by
    simpa only [id_eq, one_div] using (hasDerivAt_id p).div_const J
  have hd0 : HasDerivAt (fun v : ℝ => F (v / J)) (J⁻¹ • deriv F (p / J)) p :=
    (F.hasDerivAt (p / J)).scomp p hquot
  have hd := hd0.const_mul ((J : ℂ)⁻¹)
  rw [hfun, hd.deriv]
  have hline : deriv F (p / J) = ((𝓕⁻ ((2 * (Real.pi : ℂ) * Complex.I) • M) :
      𝓢(ℝ, ℂ))) (p / J) := by
    rw [← fderiv_apply_one_eq_deriv, ← SchwartzMap.lineDerivOp_apply_eq_fderiv,
      SchwartzMap.lineDerivOp_fourierInv_eq]
    rfl
  rw [hline, wigner_section_transform Q q p (-M) hM]
  rw [FourierTransform.fourierInv_neg, FourierTransform.fourierInv_smul]
  simp only [_root_.neg_apply, _root_.smul_apply, smul_eq_mul, Complex.real_smul,
    Complex.ofReal_inv]
  have hJc : (J : ℂ) = 2 * (Real.pi : ℂ) := by simp [J]
  rw [← hJc]
  have hJc₀ : (J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJ
  change (J : ℂ)⁻¹ * -(𝓕⁻ M) (p / J) =
    Complex.I * ((J : ℂ)⁻¹ * ((J : ℂ)⁻¹ * (((J : ℂ) * Complex.I) * (𝓕⁻ M) (p / J))))
  calc
    _ = ((J : ℂ)⁻¹ * (𝓕⁻ M) (p / J)) * (Complex.I * Complex.I) := by
      rw [Complex.I_mul_I, mul_neg_one, mul_neg]
    _ = _ := by field_simp

/-- The squared Hilbert–Schmidt norm of the position commutator equals 2π times
the squared integral of the momentum derivative of the Wigner transform. -/
theorem position_commutator_trace_sq {w : Set Position} [Countable w]
    (b : HilbertBasis w ℂ Position) {K : ℝ × ℝ → ℂ}
    (hQ : MemLp (fun xy : ℝ × ℝ => ((xy.1 - xy.2 : ℝ) : ℂ) * K xy) 2 μ₂)
    (hsec : ∀ q : ℝ, ∃ S : 𝓢(ℝ, ℂ), ∀ u, S u = K (q - u / 2, q + u / 2))
    (hW : Integrable (fun z : ℝ × ℝ =>
      ‖deriv (fun p : ℝ => wigner K (z.1, p)) z.2‖ ^ 2) μ₂) :
    let Q := fun xy : ℝ × ℝ => ((xy.1 - xy.2 : ℝ) : ℂ) * K xy
    let C := integralKernelOp μ Q hQ
    trace (star C * C)
        (isTraceClass_star_mul_self_of_isHilbertSchmidt (integralKernelOp_hilbertSchmidt μ Q hQ)) =
      ((2 * Real.pi * ∫ z : ℝ × ℝ, ‖deriv (fun p : ℝ => wigner K (z.1, p)) z.2‖ ^ 2 ∂μ₂ : ℝ) :
        ℂ) := by
  let Q (xy : ℝ × ℝ) := ((xy.1 - xy.2 : ℝ) : ℂ) * K xy
  have hQsec (q : ℝ) : ∃ S : 𝓢(ℝ, ℂ), ∀ u, S u = Q (q - u / 2, q + u / 2) := by
    obtain ⟨S, hS⟩ := hsec q
    exact ⟨-relativeCoordinate S, relativeCoordinate_section K q S hS⟩
  have hnorm (z : ℝ × ℝ) :
      ‖wigner Q z‖ ^ 2 = ‖deriv (fun p : ℝ => wigner K (z.1, p)) z.2‖ ^ 2 := by
    obtain ⟨S, hS⟩ := hsec z.1
    have h := wigner_position_derivative K z.1 z.2 S hS
    change wigner Q z = _ at h
    rw [h, norm_mul, Complex.norm_I, one_mul]
  have hQW : Integrable (fun z => ‖wigner Q z‖ ^ 2) μ₂ := by
    simpa only [hnorm] using hW
  have h := wigner_trace_star_mul b hQ hQsec hQW
  dsimp only at h ⊢
  have hnorm' (z : ℝ × ℝ) : ‖wigner (fun xy : ℝ × ℝ =>
      ((xy.1 - xy.2 : ℝ) : ℂ) * K xy) z‖ ^ 2 =
      ‖deriv (fun p : ℝ => wigner K (z.1, p)) z.2‖ ^ 2 := hnorm z
  simpa only [hnorm'] using h

end D5.S3.Quantum.Analysis.Wigner
