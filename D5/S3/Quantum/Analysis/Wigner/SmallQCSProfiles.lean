/- GID: D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/Wigner/SmallQCSProfiles
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact phase-space mass and vanishing gradient ratio for Gaussian and packet mixtures. -/

import D5.S3.Quantum.Analysis.Wigner.PacketPureState
import D5.S3.Quantum.Analysis.Wigner.ThermalGaussian
import OmegaBuild.Commands

/-! # Exact mass in the Gaussian and packet mixture -/

compile_only_with_mathlib

noncomputable section

open MeasureTheory Set
open scoped BigOperators SchwartzMap

set_option autoImplicit false

namespace D5.S3.Quantum.Analysis.Wigner

private theorem thermalProfile_schwartz {s : ℝ} (hs : 0 < s) :
    ∃ W : 𝓢(ℝ × ℝ, ℝ), ∀ z, W z = thermalProfile s z := by
  let V := WithLp 2 (ℝ × ℝ)
  let e : (ℝ × ℝ) ≃L[ℝ] V := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
  let scale : V ≃L[ℝ] V :=
    (LinearEquiv.smulOfNeZero ℝ V (Real.sqrt (2 / s)) (by positivity)).toContinuousLinearEquiv
  obtain ⟨g, hg⟩ := GaussianSchwartz.exists_gaussian_schwartz V
  refine ⟨(Real.pi * s)⁻¹ • SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (e.trans scale) g, ?_⟩
  intro z
  change (Real.pi * s)⁻¹ * g (scale (e z)) = thermalProfile s z
  rw [hg, WithLp.prod_norm_sq_eq_of_L2]
  change (Real.pi * s)⁻¹ * Real.exp (-2⁻¹ * (‖Real.sqrt (2 / s) * z.1‖ ^ 2 +
    ‖Real.sqrt (2 / s) * z.2‖ ^ 2)) = _
  simp only [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 / s)]
  unfold thermalProfile
  congr 2
  ring

/-- The real-quadrature mixture with (k) equally weighted position displacements. -/
def thermalPacketProfile {k : ℕ} (thermal packet : (ℝ × ℝ) → ℝ) (d t : ℝ)
    (z : ℝ × ℝ) : ℝ :=
  let b : Fin (k + 1) → ℝ := Fin.cons 1 (fun _ => 0)
  let c : Fin (k + 1) → ℝ := Fin.cons (1 / 2) (fun _ => 1 / (2 * (k : ℝ)))
  ∑ i, ((1 - t) * b i + t * c i) *
    Fin.cons (α := fun _ => (ℝ × ℝ) → ℝ) thermal (fun _ => packet) i (z - (d * (i.val : ℝ), 0))

/-- At every mass (Ngeq 1), these kernel transforms admit a translated mixture with exact
absolute mass and arbitrarily small squared gradient relative to the squared profile. -/
theorem thermal_packet_exact_profile {N E : ℝ} (hN : 1 ≤ N) (hE : 0 < E) :
    ∃ (s : ℝ) (_ : 1 < s) (m : ℕ) (a : Fin m → ℝ) (r : ℝ) (_ : ‖packetSumVector a r‖ = 1)
      (k : ℕ) (_ : 0 < k) (d : ℝ) (_ : 0 < d) (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1),
      let F := thermalPacketProfile (k := k) (thermalProfile s)
        (fun z => (wigner (pureKernel (packetSum a r)) z).re) d t
      (∫ z, ‖F z‖) = N ∧
      0 < (∫ z, (F z) ^ 2) ∧
      (∑ j, ∫ z, (fderiv ℝ F z (quadratureDirections j)) ^ 2) < 2 * E * ∫ z, (F z) ^ 2 := by
  let A : ℝ := 1 / (2 * Real.pi)
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨m, a, r, hnorm, _, hmass⟩ := packet_wigner_mass_unbounded (2 * N - 1)
  obtain ⟨P, hP⟩ := packet_wigner_schwartz a r
  have hmass' : 2 * N - 1 < ∫ z, ‖P z‖ := by simpa [hP, Real.norm_eq_abs] using hmass
  have hPsq : (∫ z, (P z) ^ 2) = A := by
    simp only [hP, packet_wigner_square_integral, hnorm, one_pow, A]
  let gradient := ∑ j, ∫ z, (fderiv ℝ P z (quadratureDirections j)) ^ 2
  let κ := gradient / (2 * A)
  have hκ : 0 ≤ κ := by
    exact div_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
      (by positivity)
  have hgrad : gradient = 2 * A * κ := by
    dsimp [κ]
    field_simp (disch := positivity)
  let s := max 1 (4 / E) + 1
  have hs : 1 < s := lt_add_of_le_of_pos (le_max_left _ _) one_pos
  have hs' : 0 < s := zero_lt_one.trans hs
  have hEs : 4 / E < s := lt_add_of_le_of_pos (le_max_right _ _) one_pos
  have hfirst : 1 / s ≤ E / 4 := by
    apply (div_le_iff₀ hs').2
    have hh := (div_lt_iff₀ hE).1 hEs
    linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (max 0 (4 * s * κ / E))
  have hk' : (0 : ℝ) < k := (le_max_left _ _).trans_lt hk
  have hsecond : s * κ / (k : ℝ) ≤ E / 4 := by
    apply (div_le_iff₀ hk').2
    have hh := (div_lt_iff₀ hE).1 ((le_max_right _ _).trans_lt hk)
    linarith
  obtain ⟨T, hT⟩ := thermalProfile_schwartz hs'
  have ht : (T : (ℝ × ℝ) → ℝ) = thermalProfile s := funext hT
  have hp : (P : (ℝ × ℝ) → ℝ) =
      fun z => (wigner (pureKernel (packetSum a r)) z).re := funext hP
  obtain ⟨hTmass, hTsq⟩ := thermalProfile_integrals hs'
  have hTsq' : (∫ z, (T z) ^ 2) = A / s := by
    rw [ht, hTsq]
    dsimp [A]
    ring_nf
  have hTgrad : (∑ j, ∫ z, (fderiv ℝ T z (quadratureDirections j)) ^ 2) = 2 * A / s^2 := by
    rw [ht, thermalProfile_gradient_integral hs']
    dsimp [A]
    field_simp
  have hsmall : 1 / s + s * κ / (k : ℝ) ≤ E / 2 := by linarith
  have h := D5.S3.Analytic.Measure.SeparatedTranslateNorms.thermal_packet_profile_estimate
    (by exact_mod_cast hk') T P quadratureDirections N E A s κ hN hE hA hs' hκ hsmall
    (by rw [ht]; exact hTmass) hmass' hTsq' hPsq hTgrad hgrad
  obtain ⟨d, hd, t, htI, hF⟩ := h
  refine ⟨s, hs, m, a, r, hnorm, k, by exact_mod_cast hk', d, hd, t, htI, ?_⟩
  have hmix :
      thermalPacketProfile (k := k) T P d t =
      fun z => ∑ i : Fin (k + 1), ((1 - t) * Fin.cons (α := fun _ => ℝ) 1 (fun _ => 0) i +
        t * Fin.cons (α := fun _ => ℝ) (1 / 2) (fun _ => 1 / (2 * (k : ℝ))) i) *
        Fin.cons (α := fun _ => 𝓢(ℝ × ℝ, ℝ)) T (fun _ => P) i (z - (d * (i.val : ℝ), 0)) := by
    funext z
    unfold thermalPacketProfile
    apply Finset.sum_congr rfl
    intro i _
    cases i using Fin.cases <;> rfl
  rw [← ht, ← hp]
  simpa only [hmix] using hF

end D5.S3.Quantum.Analysis.Wigner
