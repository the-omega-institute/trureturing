/- GID: D5/S3/Quantum/Analysis/Wigner/PacketPureState
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/Wigner/PacketPureState
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Unbounded absolute Wigner mass for positive trace-one one-mode pure states. -/

import D5.S3.Quantum.Analysis.Wigner.PacketMass
import D5.S3.Quantum.Analysis.NullConeGravity.NullDiamondKernelHS
import D5.S3.Quantum.Analysis.TraceClass.Basic
import OmegaBuild.Commands

/-! # Pure-state realization of the Gaussian packet seed -/

compile_only_with_mathlib

noncomputable section

open MeasureTheory Filter InnerProductSpace
open scoped ComplexConjugate ComplexOrder InnerProductSpace SchwartzMap

set_option autoImplicit false

namespace D5.S3.Quantum.Analysis.Wigner

private theorem rankOne_diagonal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v w : H) : ⟪w, rankOne ℂ v v w⟫_ℂ = ((‖⟪w, v⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
  rw [rankOne_apply, inner_smul_right, ← inner_conj_symm v w, RCLike.conj_mul]
  norm_cast

/-- The trace of a rank-one operator formed from a vector and itself. -/
theorem rankOne_trace {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (v : H) :
    ∃ h : IsTraceClass (rankOne ℂ v v), trace (rankOne ℂ v v) h = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ H
  have hp : 0 ≤ rankOne ℂ v v :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_rankOne_self v)
  have hs := hasSum_norm_sq_inner_basis b v
  have htrace : IsTraceClass (rankOne ℂ v v) := by
    refine ⟨w, b, ?_⟩
    simp only [CFC.abs_of_nonneg _ hp, rankOne_diagonal, Complex.ofReal_re]
    exact hs.summable
  refine ⟨htrace, ?_⟩
  rw [trace_eq_of_hilbertBasis_of_nonneg hp htrace b]
  simp_rw [rankOne_diagonal]
  exact (Complex.hasSum_ofReal.mpr hs).tsum_eq

/-- A pure-state kernel is square integrable whenever its wavefunction is square integrable. -/
theorem memLp_pureKernel {ψ : ℝ → ℂ} (hψ : MemLp ψ 2 volume) :
    MemLp (pureKernel ψ) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm ?_).mpr
  · have hi := (memLp_two_iff_integrable_sq_norm hψ.aestronglyMeasurable).mp hψ
    rw [Measure.volume_eq_prod ℝ ℝ]
    simpa only [pureKernel, norm_mul, mul_pow, Complex.norm_conj] using hi.mul_prod hi
  · exact hψ.aestronglyMeasurable.comp_fst.mul
      (Complex.continuous_conj.comp_aestronglyMeasurable hψ.aestronglyMeasurable.comp_snd)

/-- The pure-state kernel of an L² representative acts by the corresponding rank-one map. -/
theorem rankOne_positionKernel {ψ : ℝ → ℂ} {v : Lp ℂ 2 (volume : Measure ℝ)}
    (hψ : (v : ℝ → ℂ) =ᵐ[volume] ψ) (hK : MemLp (pureKernel ψ) 2 volume) :
    NullConeGravity.integralKernelOp volume (pureKernel ψ) hK = rankOne ℂ v v := by
  ext f : 1
  apply Lp.ext
  filter_upwards [NullConeGravity.integralKernelOp_ae volume (pureKernel ψ) hK f,
    Lp.coeFn_smul ⟪v, f⟫_ℂ v, hψ] with x hx hsmul hv
  rw [rankOne_apply, hx, hsmul]
  change (∫ y, (ψ x * conj (ψ y)) * f y) = ⟪v, f⟫_ℂ * v x
  rw [hv, mul_comm, L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hψ] with y hy
  rw [hy]
  simp only [RCLike.inner_apply]
  ring

/-- Actual positive trace-one rank-one projections on complex position L² have unbounded
absolute Wigner mass. The displayed square-integrable kernel represents the projection. -/
theorem pure_state_wigner_mass_unbounded (M : ℝ) :
    ∃ (m : ℕ) (a : Fin m → ℝ) (r : ℝ)
      (hK : MemLp (pureKernel (packetSum a r)) 2 volume),
      let ρ := NullConeGravity.integralKernelOp volume (pureKernel (packetSum a r)) hK
      0 ≤ ρ ∧ IsStarProjection ρ ∧ (∃ ht : IsTraceClass ρ, trace ρ ht = 1) ∧
        ∃ W : 𝓢(ℝ × ℝ, ℝ),
          (∀ z, (W z : ℂ) = wigner (pureKernel (packetSum a r)) z) ∧
          (∫ z, W z) = 1 ∧ (∫ z, (W z) ^ 2) = 1 / (2 * Real.pi) ∧
          M < ∫ z, ‖W z‖ := by
  obtain ⟨m, a, r, hnorm, _, hm⟩ := packet_wigner_mass_unbounded M
  let v := packetSumVector a r
  have hv := packetSumVector_ae a r
  have hψ : MemLp (packetSum a r) 2 volume := (Lp.memLp v).ae_eq hv
  have hK := memLp_pureKernel hψ
  refine ⟨m, a, r, hK, ?_⟩
  dsimp only
  rw [rankOne_positionKernel hv hK]
  refine ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr (isPositive_rankOne_self v),
    isStarProjection_rankOne_self hnorm, ?_, ?_⟩
  · obtain ⟨ht, htr⟩ := rankOne_trace v
    refine ⟨ht, ?_⟩
    change ‖v‖ = 1 at hnorm
    simpa [hnorm] using htr
  · obtain ⟨W, hW⟩ := packet_wigner_schwartz a r
    refine ⟨W, fun z => ?_, ?_, ?_, ?_⟩
    · rw [hW]
      exact wigner_packet_sum_real a r z
    · simpa only [hW, packet_wigner_integral, hnorm, one_pow]
    · simpa only [hW, packet_wigner_square_integral, hnorm, one_pow]
    · simpa only [hW, Real.norm_eq_abs] using hm

end D5.S3.Quantum.Analysis.Wigner
