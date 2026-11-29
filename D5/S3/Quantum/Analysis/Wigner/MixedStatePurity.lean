/- GID: D5/S3/Quantum/Analysis/Wigner/MixedStatePurity
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/Wigner/MixedStatePurity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact operator purity of the positive thermal-packet Wigner mixtures. -/

import D5.S3.Quantum.Analysis.Wigner.KernelPlancherel
import D5.S3.Quantum.Analysis.Wigner.MixedState
import OmegaBuild.Commands

/-! # Purity of the thermal-packet mixtures -/

compile_only_with_mathlib

set_option autoImplicit false

noncomputable section

open MeasureTheory NullConeGravity HilbertSchmidt
open scoped ComplexConjugate ComplexOrder SchwartzMap

namespace D5.S3.Quantum.Analysis.Wigner

local notation "μ" => (volume : Measure ℝ)
local notation "μ₂" => (Measure.prod (volume : Measure ℝ) volume)

private theorem gaussian_section_schwartz {b : ℝ} (hb : 0 < b) (c C : ℝ) :
    ∃ f : 𝓢(ℝ, ℂ), ∀ u, f u = ((C * Real.exp (-b * (u - c) ^ 2) : ℝ) : ℂ) := by
  let s : ℝ ≃L[ℝ] ℝ :=
    (LinearEquiv.smulOfNeZero ℝ ℝ (Real.sqrt (2 * b)) (by positivity)).toContinuousLinearEquiv
  let shift (u : ℝ) := u - c
  have hm : shift.HasTemperateGrowth :=
    (ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth.sub (Function.HasTemperateGrowth.const c)
  have hi : AntilipschitzWith 1 shift := by
    apply Isometry.antilipschitzWith
    intro x y
    simp only [edist_dist, dist_eq_norm, shift, sub_sub_sub_cancel_right]
  obtain ⟨g, hg⟩ := GaussianSchwartz.exists_gaussian_schwartz ℝ
  refine ⟨SchwartzMap.postcompCLM Complex.ofRealCLM
    (C • SchwartzMap.compCLMOfAntilipschitz ℝ hm hi
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ s g)), ?_⟩
  intro u
  rw [SchwartzMap.postcompCLM_apply]
  change ((C * g (s (shift u)) : ℝ) : ℂ) = _
  rw [Complex.ofReal_inj, hg]
  change C * Real.exp (-2⁻¹ * ‖Real.sqrt (2 * b) * (u - c)‖ ^ 2) = _
  simp only [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * b)]
  congr 2
  ring

private theorem cross_section_schwartz (a b q : ℝ) :
    ∃ f : 𝓢(ℝ, ℂ), ∀ u, f u = crossKernel a b (q - u / 2, q + u / 2) := by
  obtain ⟨f, hf⟩ := gaussian_section_schwartz (by norm_num : (0 : ℝ) < 1 / 4) (b - a)
    ((Real.sqrt (Real.sqrt Real.pi))⁻¹ ^ 2 * Real.exp (-(q - (a + b) / 2) ^ 2))
  refine ⟨f, fun u => ?_⟩
  have he : -((q - u / 2) - a) ^ 2 / 2 + -((q + u / 2) - b) ^ 2 / 2 =
      -(q - (a + b) / 2) ^ 2 + -(1 / 4 : ℝ) * (u - (b - a)) ^ 2 := by ring
  rw [hf]
  simp only [crossKernel, packet, Complex.ofReal_inj]
  rw [show ∀ C x y : ℝ, (C * x) * (C * y) = C ^ 2 * (x * y) by intros; ring,
    ← Real.exp_add, he, Real.exp_add, mul_assoc]

private theorem packet_section_schwartz {m : ℕ} (a : Fin m → ℝ) (r q : ℝ) :
    ∃ f : 𝓢(ℝ, ℂ), ∀ u, f u = pureKernel (packetSum a r) (q - u / 2, q + u / 2) := by
  choose f hf using fun i j : Fin m => cross_section_schwartz (a i) (a j) q
  refine ⟨(r : ℂ) ^ 2 • ∑ i, ∑ j, f i j, fun u => ?_⟩
  simp only [smul_apply, sum_apply, hf, smul_eq_mul, pureKernel, packetSum, crossKernel,
    Complex.conj_ofReal]
  simp only [Complex.ofReal_mul, Complex.ofReal_sum]
  let A (i : Fin m) : ℂ := packet (a i) (q - u / 2)
  let B (i : Fin m) : ℂ := packet (a i) (q + u / 2)
  change (r : ℂ) ^ 2 * (∑ i, ∑ j, A i * B j) =
    ((r : ℂ) * ∑ i, A i) * ((r : ℂ) * ∑ j, B j)
  rw [show ((r : ℂ) * ∑ i, A i) * ((r : ℂ) * ∑ j, B j) =
    (r : ℂ) ^ 2 * ((∑ i, A i) * ∑ j, B j) by ring, Finset.sum_mul]
  simp_rw [Finset.mul_sum]

private theorem thermal_section_schwartz {s : ℝ} (hs : 0 < s) (q : ℝ) :
    ∃ f : 𝓢(ℝ, ℂ), ∀ u, f u = thermalKernel s (q - u / 2, q + u / 2) := by
  obtain ⟨f, hf⟩ := gaussian_section_schwartz (show 0 < s / 4 by positivity) 0
    ((Real.sqrt (Real.pi * s))⁻¹ * Real.exp (-q ^ 2 / s))
  refine ⟨f, fun u => ?_⟩
  rw [hf]
  simp only [thermalKernel, Complex.ofReal_inj, mul_assoc, ← Real.exp_add, sub_zero]
  congr 2
  ring

private theorem mixed_section_schwartz {k m : ℕ} {s : ℝ} (hs : 0 < s) (a : Fin m → ℝ)
    (r d t q : ℝ) :
    ∃ f : 𝓢(ℝ, ℂ), ∀ u,
      f u = thermalPacketKernel (k := k) s (packetSum a r) d t (q - u / 2, q + u / 2) := by
  let K := Fin.cons (α := fun _ => ℝ × ℝ → ℂ) (thermalKernel s)
    (fun _ : Fin k => pureKernel (packetSum a r))
  let w (i : Fin (k + 1)) := (1 - t) * Fin.cons (α := fun _ => ℝ) 1 (fun _ => 0) i +
    t * Fin.cons (α := fun _ => ℝ) (1 / 2) (fun _ => 1 / (2 * (k : ℝ))) i
  have h (i : Fin (k + 1)) : ∃ f : 𝓢(ℝ, ℂ), ∀ u,
      f u = K i (q - d * (i.val : ℝ) - u / 2, q - d * (i.val : ℝ) + u / 2) := by
    cases i using Fin.cases with
    | zero => exact thermal_section_schwartz hs _
    | succ i => exact packet_section_schwartz a r _
  choose f hf using h
  refine ⟨∑ i, (w i : ℂ) • f i, fun u => ?_⟩
  simp only [sum_apply, smul_apply, smul_eq_mul, hf]
  change _ = ∑ i, (w i : ℂ) * K i (q - u / 2 - d * (i.val : ℝ), q + u / 2 - d * (i.val : ℝ))
  apply Finset.sum_congr rfl
  intro i _
  congr 3 <;> ring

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
  have h := wigner_trace_star_mul b hK (mixed_section_schwartz (k := k) hs a r d t)
    (mixed_wigner_sq_integrable (k := k) hs a r d t)
  have hW (z : ℝ × ℝ) : ‖wigner K z‖ ^ 2 = (wigner K z).re ^ 2 := by
    rw [show wigner K z = _ from wigner_thermalPacketKernel hs a r d t z]
    simp only [Complex.norm_real, Complex.ofReal_re, Real.norm_eq_abs, sq_abs]
  change trace (star T * T) _ = ((2 * Real.pi * ∫ z, ‖wigner K z‖ ^ 2 ∂μ₂ : ℝ) : ℂ) at h
  simp_rw [hW] at h
  have hprod : star T * T = T * T := congrArg (· * T) hself
  change ∃ ht : IsTraceClass (T * T), trace (T * T) ht = _
  exact hprod ▸ ⟨_, h⟩

end D5.S3.Quantum.Analysis.Wigner
