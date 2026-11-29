/- GID: D5/S3/Quantum/Analysis/Wigner/MixedStatePurity
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/Wigner/MixedStatePurity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact operator purity of the positive thermal-packet Wigner mixtures. -/

import D5.S3.Quantum.Analysis.Wigner.MixedState
import D5.S3.Quantum.Analysis.Wigner.MomentumTransform
import D5.S3.Quantum.Analysis.Wigner.SmallQCSProfiles
import OmegaBuild.Commands

/-! # Purity of the thermal-packet mixtures -/

compile_only_with_mathlib

set_option autoImplicit false

noncomputable section

open MeasureTheory NullConeGravity HilbertSchmidt
open scoped ComplexOrder SchwartzMap

namespace D5.S3.Quantum.Analysis.Wigner

local notation "μ" => (volume : Measure ℝ)
local notation "μ₂" => (Measure.prod (volume : Measure ℝ) volume)

private theorem mixed_wigner_sq_integrable {k m : ℕ} {s : ℝ} (hs : 0 < s) (a : Fin m → ℝ)
    (r d t : ℝ) : Integrable
      (fun z => ‖wigner (thermalPacketKernel (k := k) s (packetSum a r) d t) z‖ ^ 2) μ₂ := by
  obtain ⟨T, hT⟩ := thermalProfile_schwartz hs
  obtain ⟨P, hP⟩ := packet_wigner_schwartz a r
  have hm (i : Fin (k + 1)) : MemLp
      (Fin.cons (α := fun _ => (ℝ × ℝ) → ℝ) (thermalProfile s)
        (fun _ => fun z => (wigner (pureKernel (packetSum a r)) z).re) i) 2
      (volume : Measure (ℝ × ℝ)) := by
    cases i using Fin.cases with
    | zero => exact (T.memLp 2 volume).ae_eq (.of_forall hT)
    | succ i => exact (P.memLp 2 volume).ae_eq (.of_forall hP)
  have hF : MemLp (thermalPacketProfile (k := k) (thermalProfile s)
      (fun z => (wigner (pureKernel (packetSum a r)) z).re) d t)
      2 (volume : Measure (ℝ × ℝ)) := by
    apply memLp_finsetSum
    intro i _
    exact ((hm i).comp_measurePreserving
      (measurePreserving_sub_right volume (d * (i.val : ℝ), 0))).const_mul _
  have hI := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).1 hF
  rw [Measure.volume_eq_prod ℝ ℝ] at hI
  simpa only [wigner_thermalPacketKernel hs, Complex.norm_real] using hI

/-- For each concrete positive mixed operator, its purity equals (2pi) times
the squared integral of its exact real Wigner profile. -/
theorem thermal_packet_purity {k m : ℕ} {s : ℝ} (hs : 0 < s) (a : Fin m → ℝ)
    (r d t : ℝ) (hK : MemLp (thermalPacketKernel (k := k) s (packetSum a r) d t) 2 μ₂)
    (hp : 0 ≤ integralKernelOp μ _ hK) :
    let K := thermalPacketKernel (k := k) s (packetSum a r) d t
    let T := integralKernelOp μ K hK
    ∃ ht : IsTraceClass (T * T), trace (T * T) ht =
      ((2 * Real.pi * ∫ z, (wigner K z).re ^ 2 ∂μ₂ : ℝ) : ℂ) := by
  let K := thermalPacketKernel (k := k) s (packetSum a r) d t
  let T := integralKernelOp μ K hK
  have hself : star T = T := (IsSelfAdjoint.of_nonneg hp).star_eq
  obtain ⟨w, b, hw⟩ := position_basis
  have : Countable w := hw
  obtain ⟨F, hF⟩ := thermal_packet_kernel_schwartz (k := k) hs a r d t
  have hsection (q : ℝ) : ∃ S : 𝓢(ℝ, ℂ), ∀ u, S u = K (q - u / 2, q + u / 2) := by
    obtain ⟨S, hS⟩ := relative_section_schwartz F q
    exact ⟨S, fun u => (hS u).trans (hF _)⟩
  have h := wigner_trace_star_mul b hK hsection (mixed_wigner_sq_integrable (k := k) hs a r d t)
  have hW (z : ℝ × ℝ) : ‖wigner K z‖ ^ 2 = (wigner K z).re ^ 2 := by
    rw [show wigner K z = _ from wigner_thermalPacketKernel hs a r d t z]
    simp only [Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs, sq_abs]
  change trace (star T * T) _ = ((2 * Real.pi * ∫ z, ‖wigner K z‖ ^ 2 ∂μ₂ : ℝ) : ℂ) at h
  simp_rw [hW] at h
  have hprod : star T * T = T * T := congrArg (· * T) hself
  change ∃ ht : IsTraceClass (T * T), trace (T * T) ht = _
  exact hprod ▸ ⟨_, h⟩

end D5.S3.Quantum.Analysis.Wigner
