/- GID: D5/S3/Quantum/Analysis/Wigner/QuadratureDomains
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/Wigner/QuadratureDomains
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Extension of weak momentum commutator pairings to the first Fourier domain. -/

import D5.S3.Quantum.Analysis.Wigner.PositionNonattainment
import D5.S3.Quantum.Analysis.Wigner.MomentumCommutator
import Mathlib.Analysis.Fourier.LpSpace
import OmegaBuild.Commands

/-! # The first momentum domain in the one-mode position representation -/

compile_only_with_mathlib

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped FourierTransform InnerProductSpace LineDeriv SchwartzMap

namespace D5.S3.Quantum.Analysis.Wigner

local notation "μ" => (volume : Measure ℝ)
local notation "H₁" => Lp ℂ 2 μ
local notation "Op" => H₁ →L[ℂ] H₁

/-- Momentum on its first L² domain, given by the Fourier multiplier (2pi ξ). -/
def momentumMul (f : H₁)
    (hf : MemLp (fun ξ : ℝ => (ξ : ℂ) * (𝓕 f : H₁) ξ) 2 μ) : H₁ :=
  (2 * Real.pi : ℝ) • (𝓕⁻ (positionMul (𝓕 f) hf) : H₁)

private def momentumGraphCore : Set (H₁ × H₁) :=
  Set.range fun f : 𝓢(ℝ, ℂ) => (f.toLp 2 μ, (momentumTest f).toLp 2 μ)

private theorem momentum_inverse_fourier (F : 𝓢(ℝ, ℂ)) :
    momentumTest (𝓕⁻ F) = (2 * Real.pi : ℝ) • (𝓕⁻ (positionTest F) : 𝓢(ℝ, ℂ)) := by
  have ht : SchwartzMap.smulLeftCLM ℂ (fun x : ℝ => inner ℝ x 1) F = positionTest F := by
    ext x
    have h : (fun x : ℝ => inner ℝ x 1).HasTemperateGrowth :=
      ((innerSL ℝ).flip (1 : ℝ)).hasTemperateGrowth
    rw [SchwartzMap.smulLeftCLM_apply_apply h, positionTest_apply]
    simp [RCLike.inner_apply, Complex.real_smul]
  unfold momentumTest
  rw [SchwartzMap.lineDerivOp_fourierInv_eq, ht, FourierTransform.fourierInv_smul, smul_smul]
  ext x
  simp only [smul_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [show -Complex.I * (2 * (Real.pi : ℂ) * Complex.I) = 2 * (Real.pi : ℂ) by
    calc
      _ = -(2 * (Real.pi : ℂ)) * (Complex.I * Complex.I) := by ring
      _ = _ := by rw [Complex.I_mul_I]; ring]

private theorem momentum_graph_mem_closure (f : H₁)
    (hf : MemLp (fun ξ : ℝ => (ξ : ℂ) * (𝓕 f : H₁) ξ) 2 μ) :
    (f, momentumMul f hf) ∈ closure momentumGraphCore := by
  let L (a : H₁ × H₁) := ((𝓕⁻ a.1 : H₁), (2 * Real.pi : ℝ) • (𝓕⁻ a.2 : H₁))
  have hi : Continuous (fun a : H₁ => (𝓕⁻ a : H₁)) :=
    (MeasureTheory.Lp.fourierTransformₗᵢ ℝ ℂ).symm.continuous
  have hscale : Continuous (fun a : H₁ × H₁ => (2 * Real.pi : ℝ) • (𝓕⁻ a.2 : H₁)) := by
    have h := hi.comp (continuous_snd : Continuous (Prod.snd : H₁ × H₁ → H₁))
    fun_prop
  have hL : Continuous L := (hi.comp continuous_fst).prodMk hscale
  have hs : L '' positionGraphCore ⊆ momentumGraphCore := by
    rintro _ ⟨_, ⟨F, rfl⟩, rfl⟩
    refine ⟨(𝓕⁻ F : 𝓢(ℝ, ℂ)), Prod.ext ?_ ?_⟩
    · exact (SchwartzMap.toLp_fourierInv_eq F).symm
    · dsimp only [L]
      rw [momentum_inverse_fourier]
      change SchwartzMap.toLpCLM ℝ ℂ 2 μ ((2 * Real.pi : ℝ) •
        (𝓕⁻ (positionTest F) : 𝓢(ℝ, ℂ))) = _
      rw [map_smul]
      exact congrArg ((2 * Real.pi : ℝ) • ·)
        (SchwartzMap.toLp_fourierInv_eq (positionTest F)).symm
  have h := mem_closure_image hL.continuousAt (position_graph_mem_closure (𝓕 f) hf)
  have he : L (𝓕 f, positionMul (𝓕 f) hf) = (f, momentumMul f hf) := by
    dsimp only [L, momentumMul]
    rw [FourierTransform.fourierInv_fourier_eq]
  rw [← he]
  exact closure_mono hs h

/-- A bounded momentum commutator pairing on Schwartz vectors extends to the
full first momentum domain. -/
theorem momentum_commutator_extend_from_schwartz {T C : Op}
    (h : ∀ f g : 𝓢(ℝ, ℂ), ⟪f.toLp 2 μ, C (g.toLp 2 μ)⟫_ℂ =
      ⟪(momentumTest f).toLp 2 μ, T (g.toLp 2 μ)⟫_ℂ -
      ⟪f.toLp 2 μ, T ((momentumTest g).toLp 2 μ)⟫_ℂ)
    (f g : H₁) (hf : MemLp (fun ξ : ℝ => (ξ : ℂ) * (𝓕 f : H₁) ξ) 2 μ)
    (hg : MemLp (fun ξ : ℝ => (ξ : ℂ) * (𝓕 g : H₁) ξ) 2 μ) :
    ⟪f, C g⟫_ℂ = ⟪momentumMul f hf, T g⟫_ℂ - ⟪f, T (momentumMul g hg)⟫_ℂ := by
  let L (a b : H₁ × H₁) := ⟪a.1, C b.1⟫_ℂ
  let R (a b : H₁ × H₁) := ⟪a.2, T b.1⟫_ℂ - ⟪a.1, T b.2⟫_ℂ
  have hL : Continuous (Function.uncurry L) :=
    continuous_fst.fst.inner (C.continuous.comp continuous_snd.fst)
  have hR : Continuous (Function.uncurry R) :=
    (continuous_fst.snd.inner (T.continuous.comp continuous_snd.fst)).sub
      (continuous_fst.fst.inner (T.continuous.comp continuous_snd.snd))
  have he : ∀ a ∈ momentumGraphCore, ∀ b ∈ momentumGraphCore, L a b = R a b := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact h a b
  exact eqOn_closure₂ he hL hR _ (momentum_graph_mem_closure f hf) _
    (momentum_graph_mem_closure g hg)

end D5.S3.Quantum.Analysis.Wigner
