/- GID: D5/S3/Quantum/Analysis/Wigner/ExactSmallQCS
   generality: I
   mirror-B: D5/B/S3/Quantum/Analysis/Wigner/ExactSmallQCS
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The exact prescribed-mass infimum for the one-mode weak commutator ratio. -/

import D5.S3.Quantum.Analysis.Wigner.MixedQCSRatio
import D5.S3.Quantum.Analysis.Wigner.QuadratureDomains
import OmegaBuild.Commands

/-! # Exact prescribed Wigner mass and the weak quadrature ratio

The weak pairings use the full first domains of position multiplication and
of the Fourier multiplier for Schrödinger momentum.
-/

compile_only_with_mathlib

set_option autoImplicit false

noncomputable section

open MeasureTheory Set NullConeGravity HilbertSchmidt
open scoped ComplexOrder FourierTransform InnerProductSpace SchwartzMap

namespace D5.S3.Quantum.Analysis.Wigner

local notation "μ" => (volume : Measure ℝ)
local notation "μ₂" => (Measure.prod (volume : Measure ℝ) volume)
local notation "H₁" => Lp ℂ 2 μ
local notation "Op" => H₁ →L[ℂ] H₁

/-- Values of the squared weak quadrature ratio for positive trace-one position
operators of given absolute Wigner mass. -/
def squaredQuadratureValues (N : ℝ) : Set ℝ :=
  {c | ∃ (K : ℝ × ℝ → ℂ) (hK : MemLp K 2 μ₂) (W : ℝ × ℝ → ℝ) (Q P : Op),
    let ρ := integralKernelOp μ K hK
    0 ≤ ρ ∧ (∃ ht : IsTraceClass ρ, trace ρ ht = 1) ∧
      Integrable W ∧ (∀ z, (W z : ℂ) = wigner K z) ∧ (∫ z, ‖W z‖) = N ∧
      (∀ (f g : H₁) (hf : MemLp (fun x : ℝ => (x : ℂ) * f x) 2 μ)
        (hg : MemLp (fun x : ℝ => (x : ℂ) * g x) 2 μ),
        ⟪f, Q g⟫_ℂ = ⟪positionMul f hf, ρ g⟫_ℂ - ⟪f, ρ (positionMul g hg)⟫_ℂ) ∧
      (∀ (f g : H₁) (hf : MemLp (fun ξ : ℝ => (ξ : ℂ) * (𝓕 f : H₁) ξ) 2 μ)
        (hg : MemLp (fun ξ : ℝ => (ξ : ℂ) * (𝓕 g : H₁) ξ) 2 μ),
        ⟪f, P g⟫_ℂ = ⟪momentumMul f hf, ρ g⟫_ℂ - ⟪f, ρ (momentumMul g hg)⟫_ℂ) ∧
      ∃ (hQ : IsHilbertSchmidt Q) (hP : IsHilbertSchmidt P) (hρ : IsTraceClass (ρ * ρ)),
        c = ((trace (star Q * Q) (isTraceClass_star_mul_self_of_isHilbertSchmidt hQ)).re +
          (trace (star P * P) (isTraceClass_star_mul_self_of_isHilbertSchmidt hP)).re) /
          (2 * (trace (ρ * ρ) hρ).re)}

/-- Every value in the exact-mass range is strictly positive. -/
theorem squaredQuadratureValues_pos {N c : ℝ} (hc : c ∈ squaredQuadratureValues N) :
    0 < c := by
  obtain ⟨K, hK, W, Q, P, hp, ⟨ht, htr⟩, _, _, _, hQpair, _, hQ, hP, hρ, hc⟩ := hc
  rw [hc]
  obtain ⟨hρ', hpur⟩ := positive_trace_one_purity hp ht htr
  exact div_pos (trace_one_commutator_numerator_pos ht htr hQ hP hQpair)
    (mul_pos two_pos hpur)

/-- At every exact prescribed mass, the finite-photon constructions give a weak
quadrature ratio below any positive squared threshold. -/
theorem squaredQuadratureValues_approach_zero {N E : ℝ} (hN : 1 ≤ N) (hE : 0 < E) :
    ∃ c ∈ squaredQuadratureValues N, c < E := by
  obtain ⟨K, W, hW, hmass, ⟨hpos, ht, htr⟩, _henergy, hQpair, hPpair,
    hQ, hP, hρ, hpQ, hpP, hp, hbound⟩ :=
    exact_wigner_mass_weak_commutator_bound hN hE
  let tQ := isTraceClass_star_mul_self_of_isHilbertSchmidt hQ
  let tP := isTraceClass_star_mul_self_of_isHilbertSchmidt hP
  have he : (trace _ tQ).re + (trace _ tP).re < 2 * E * (trace _ hρ).re := hbound
  refine ⟨((trace _ tQ).re + (trace _ tP).re) / (2 * (trace _ hρ).re),
    ⟨K, K.memLp 2 volume, W, _, _, hpos, ⟨ht, htr⟩, W.integrable, hW, hmass,
      hQpair, momentum_commutator_extend_from_schwartz hPpair, hQ, hP, hρ, rfl⟩, ?_⟩
  apply (div_lt_iff₀ (mul_pos two_pos hp)).2
  linarith [he]

/-- The squared weak quadrature ratio has infimum zero at each finite prescribed
Wigner mass, and zero is absent from the range. -/
theorem squaredQuadratureValues_infimum {N : ℝ} (hN : 1 ≤ N) :
    sInf (squaredQuadratureValues N) = 0 ∧ 0 ∉ squaredQuadratureValues N := by
  obtain ⟨r, hr, _⟩ := squaredQuadratureValues_approach_zero hN one_pos
  refine ⟨csInf_eq_of_forall_ge_of_forall_gt_exists_lt ⟨r, hr⟩
    (fun _ hx => (squaredQuadratureValues_pos hx).le)
    (fun _ he => squaredQuadratureValues_approach_zero hN he), ?_⟩
  exact fun h => (lt_irrefl (0 : ℝ)) (squaredQuadratureValues_pos h)

end D5.S3.Quantum.Analysis.Wigner
