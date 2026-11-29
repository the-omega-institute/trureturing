/- GID: D5/S3/Quantum/Analysis/Wigner/MomentumTransform
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/Wigner/MomentumTransform
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Differentiation in the center coordinate of the one-mode Wigner transform. -/

import D5.S3.Quantum.Analysis.Wigner.KernelPlancherel
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import OmegaBuild.Commands

/-! # Center-coordinate differentiation of Schwartz kernels -/

compile_only_with_mathlib

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set
open scoped LineDeriv SchwartzMap Topology

namespace D5.S3.Quantum.Analysis.Wigner

private def atCenter (q u : ℝ) : ℝ × ℝ := (q - u / 2, q + u / 2)

/-- Restriction to a line of fixed center is Schwartz in the relative coordinate. -/
theorem relative_section_schwartz (K : 𝓢(ℝ × ℝ, ℂ)) (q : ℝ) :
    ∃ S : 𝓢(ℝ, ℂ), ∀ u, S u = K (q - u / 2, q + u / 2) := by
  let L : ℝ →L[ℝ] ℝ × ℝ := ((-(1 / 2 : ℝ)) • ContinuousLinearMap.id ℝ ℝ).prod
    ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
  have hL (u : ℝ) : atCenter q u = L u + (q, q) := by
    ext <;> simp [atCenter, L] <;> ring
  have hg : (atCenter q).HasTemperateGrowth := by
    have h := L.hasTemperateGrowth.add (Function.HasTemperateGrowth.const (q, q))
    rw [funext hL]
    exact h
  have ha : AntilipschitzWith 2 (atCenter q) := by
    apply AntilipschitzWith.of_le_mul_dist
    intro u v
    rw [Prod.dist_eq, Real.dist_eq]
    have he : (atCenter q u).1 - (atCenter q v).1 = -(u - v) / 2 := by
      unfold atCenter
      dsimp only
      ring
    have hh : |u - v| ≤ 2 * |(atCenter q u).1 - (atCenter q v).1| := by
      rw [he, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    simpa only [NNReal.coe_ofNat, Real.dist_eq] using
      hh.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num : (0 : ℝ) ≤ 2))
  exact ⟨SchwartzMap.compCLMOfAntilipschitz ℂ hg ha K, fun _ => rfl⟩

private theorem norm_relative_le (q u : ℝ) : ‖u‖ ≤ 2 * ‖atCenter q u‖ := by
  have ht : ‖u‖ = ‖(atCenter q u).2 - (atCenter q u).1‖ := by
    congr 1
    unfold atCenter
    dsimp only
    ring
  rw [ht]
  have h₁ : ‖(atCenter q u).1‖ ≤ ‖atCenter q u‖ := le_max_left _ _
  have h₂ : ‖(atCenter q u).2‖ ≤ ‖atCenter q u‖ := le_max_right _ _
  linarith [norm_sub_le (atCenter q u).2 (atCenter q u).1]

private def relativeBound (K : 𝓢(ℝ × ℝ, ℂ)) (u : ℝ) : ℝ :=
  (SchwartzMap.seminorm ℝ 0 0 K + 4 * SchwartzMap.seminorm ℝ 2 0 K) * (1 + u ^ 2)⁻¹

private theorem relativeBound_integrable (K : 𝓢(ℝ × ℝ, ℂ)) :
    Integrable (relativeBound K) :=
  integrable_inv_one_add_sq.const_mul _

private theorem relativeBound_le (K : 𝓢(ℝ × ℝ, ℂ)) (q u : ℝ) :
    ‖K (atCenter q u)‖ ≤ relativeBound K u := by
  have h := norm_relative_le q u
  have hsq : u ^ 2 ≤ 4 * ‖atCenter q u‖ ^ 2 := by
    have hs := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [Real.norm_eq_abs, sq_abs, mul_pow] at hs
    norm_num at hs
    exact hs
  unfold relativeBound
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).2
  rw [mul_add, mul_one]
  have h₂ := SchwartzMap.norm_pow_mul_le_seminorm ℝ K 2 (atCenter q u)
  have h₀ := SchwartzMap.norm_le_seminorm ℝ K (atCenter q u)
  calc
    _ ≤ ‖K (atCenter q u)‖ + 4 * (‖atCenter q u‖ ^ 2 * ‖K (atCenter q u)‖) := by
      have hprod := mul_le_mul_of_nonneg_left hsq (norm_nonneg (K (atCenter q u)))
      linarith
    _ ≤ _ := by linarith

private theorem phase_norm (p u : ℝ) : ‖Complex.exp (Complex.I * (p : ℂ) * u)‖ = 1 := by
  simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]

/-- The Wigner transform of the diagonal position derivative is the center derivative. -/
theorem wigner_center_derivative (K : 𝓢(ℝ × ℝ, ℂ)) (q p : ℝ) :
    HasDerivAt (fun v : ℝ => wigner K (v, p))
      (wigner (∂_{((1 : ℝ), (1 : ℝ))} K : 𝓢(ℝ × ℝ, ℂ)) (q, p)) q := by
  let D : 𝓢(ℝ × ℝ, ℂ) := ∂_{((1 : ℝ), (1 : ℝ))} K
  let F (v u : ℝ) := Complex.exp (Complex.I * (p : ℂ) * u) * K (atCenter v u)
  let F' (v u : ℝ) := Complex.exp (Complex.I * (p : ℂ) * u) * D (atCenter v u)
  have hF (v : ℝ) : Continuous (F v) := by
    unfold F atCenter
    exact (by fun_prop : Continuous (fun u : ℝ => Complex.exp (Complex.I * (p : ℂ) * u))).mul
      (K.continuous.comp (by fun_prop))
  have hF' (v : ℝ) : Continuous (F' v) := by
    unfold F' atCenter
    exact (by fun_prop : Continuous (fun u : ℝ => Complex.exp (Complex.I * (p : ℂ) * u))).mul
      (D.continuous.comp (by fun_prop))
  have hI : Integrable (F q) := (relativeBound_integrable K).mono' (hF q).aestronglyMeasurable
    (.of_forall fun u => by
      simpa only [F, norm_mul, phase_norm, one_mul] using relativeBound_le K q u)
  have hD : ∀ v u, HasDerivAt (fun v => F v u) (F' v u) v := by
    intro v u
    have hc : HasDerivAt (fun v => atCenter v u) ((1 : ℝ), (1 : ℝ)) v :=
      ((hasDerivAt_id v).sub_const (u / 2)).prodMk ((hasDerivAt_id v).add_const (u / 2))
    have h := ((K.hasFDerivAt (atCenter v u)).comp_hasDerivAt v hc).const_mul
      (Complex.exp (Complex.I * (p : ℂ) * u))
    change HasDerivAt (fun v => F v u) (F' v u) v
    have he : F' v u = Complex.exp (Complex.I * (p : ℂ) * u) *
        fderiv ℝ K (atCenter v u) ((1 : ℝ), (1 : ℝ)) := by
      simp only [F', D, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    rw [he]
    exact h
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (s := Set.univ) (μ := (volume : Measure ℝ)) (bound := relativeBound D)
    Filter.univ_mem (.of_forall fun v => (hF v).aestronglyMeasurable)
    hI (hF' q).aestronglyMeasurable
    (.of_forall fun u v _ => by
      simpa only [F', norm_mul, phase_norm, one_mul] using relativeBound_le D v u)
    (relativeBound_integrable D) (.of_forall fun u v _ => hD v u)).2
  exact h.const_mul ((2 * (Real.pi : ℂ))⁻¹)

end D5.S3.Quantum.Analysis.Wigner
