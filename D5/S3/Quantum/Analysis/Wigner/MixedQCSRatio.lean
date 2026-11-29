/- GID: D5/S3/Quantum/Analysis/Wigner/MixedQCSRatio
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/Wigner/MixedQCSRatio
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact commutator and purity normalization for the mixed Wigner profiles. -/

import D5.S3.Quantum.Analysis.Wigner.MixedStatePurity
import D5.S3.Quantum.Analysis.Wigner.MixedSchwartzKernel
import D5.S3.Quantum.Analysis.Wigner.MomentumCommutator
import D5.S3.Quantum.Analysis.Wigner.OscillatorEnergy
import D5.S3.Quantum.Analysis.Wigner.PositionCommutator
import OmegaBuild.Commands

/-! # Hilbert–Schmidt commutator traces for the exact mixed states -/

compile_only_with_mathlib

set_option autoImplicit false

noncomputable section

open MeasureTheory NullConeGravity HilbertSchmidt
open scoped ComplexOrder InnerProductSpace LineDeriv SchwartzMap

namespace D5.S3.Quantum.Analysis.Wigner

local notation "μ" => (volume : Measure ℝ)
local notation "μ₂" => (Measure.prod (volume : Measure ℝ) volume)
local notation "H₁" => Lp ℂ 2 μ

private theorem profile_schwartz {k m : ℕ} {s : ℝ} (hs : 0 < s) (a : Fin m → ℝ)
    (r d t : ℝ) : ∃ W : 𝓢(ℝ × ℝ, ℝ), ∀ z,
      (W z : ℂ) = wigner (thermalPacketKernel (k := k) s (packetSum a r) d t) z := by
  obtain ⟨T, hT⟩ := thermalProfile_schwartz hs
  obtain ⟨P, hP⟩ := packet_wigner_schwartz a r
  let v (i : Fin (k + 1)) := d * (i.val : ℝ)
  let c (i : Fin (k + 1)) := (1 - t) * Fin.cons (α := fun _ => ℝ) 1 (fun _ => 0) i +
    t * Fin.cons (α := fun _ => ℝ) (1 / 2) (fun _ => 1 / (2 * (k : ℝ))) i
  let S : Fin (k + 1) → 𝓢(ℝ × ℝ, ℝ) := Fin.cons (α := fun _ => 𝓢(ℝ × ℝ, ℝ)) T fun _ => P
  let tr (b : ℝ) (z : ℝ × ℝ) := z - (b, 0)
  have hg (b : ℝ) : (tr b).HasTemperateGrowth :=
    (ContinuousLinearMap.id ℝ (ℝ × ℝ)).hasTemperateGrowth.sub (Function.HasTemperateGrowth.const _)
  have ha (b : ℝ) : AntilipschitzWith 1 (tr b) :=
    Isometry.antilipschitzWith (by intro x y; simp only [edist_dist, dist_eq_norm,
      tr, sub_sub_sub_cancel_right])
  refine ⟨∑ i, c i • SchwartzMap.compCLMOfAntilipschitz ℝ (hg (v i)) (ha (v i)) (S i), ?_⟩
  intro z
  rw [wigner_thermalPacketKernel hs]
  apply (Complex.ofReal_inj).2
  simp only [sum_apply, smul_apply, smul_eq_mul]
  change (∑ i, c i * S i (tr (v i) z)) = _
  apply Finset.sum_congr rfl
  intro i _
  cases i using Fin.cases with
  | zero => rw [show S 0 (tr (v 0) z) = thermalProfile s (tr (v 0) z) from hT _]; rfl
  | succ i =>
    rw [show S i.succ (tr (v i.succ) z) =
      (wigner (pureKernel (packetSum a r)) (tr (v i.succ) z)).re from hP _]
    rfl

private def qKernel (K : 𝓢(ℝ × ℝ, ℂ)) : 𝓢(ℝ × ℝ, ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun xy : ℝ × ℝ => xy.1 - xy.2) K

private theorem qKernel_apply (K : 𝓢(ℝ × ℝ, ℂ)) (xy : ℝ × ℝ) :
    qKernel K xy = ((xy.1 - xy.2 : ℝ) : ℂ) * K xy := by
  have h : (fun xy : ℝ × ℝ => xy.1 - xy.2).HasTemperateGrowth :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ) - (ContinuousLinearMap.snd ℝ ℝ ℝ)).hasTemperateGrowth
  rw [qKernel, SchwartzMap.smulLeftCLM_apply_apply h, Complex.real_smul]

private def pKernel (K : 𝓢(ℝ × ℝ, ℂ)) : 𝓢(ℝ × ℝ, ℂ) :=
  -Complex.I • ∂_{((1 : ℝ), (1 : ℝ))} K

private theorem wigner_smul (c : ℂ) (D : 𝓢(ℝ × ℝ, ℂ)) (z : ℝ × ℝ) :
    wigner (c • D : 𝓢(ℝ × ℝ, ℂ)) z = c * wigner D z := by
  unfold wigner
  simp_rw [smul_apply, smul_eq_mul, mul_left_comm (Complex.exp _) c, integral_const_mul]
  ring

private theorem derivative_profile (W : 𝓢(ℝ × ℝ, ℝ)) (x v : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => ((W (x + t • v) : ℝ) : ℂ))
      (fderiv ℝ W x v : ℝ) 0 := by
  have hc : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hp : x + (0 : ℝ) • v = x := by simp
  have h := ((W.hasFDerivAt x).comp_hasDerivAt_of_eq 0 hc hp.symm).ofReal_comp
  exact h

private theorem trace_kernel_sq (D : 𝓢(ℝ × ℝ, ℂ)) {W : 𝓢(ℝ × ℝ, ℝ)} (v : ℝ × ℝ)
    (hD : ∀ z, ‖wigner D z‖ ^ 2 = (fderiv ℝ W z v) ^ 2) :
    let C := integralKernelOp μ D (D.memLp 2 volume)
    ∃ hC : IsTraceClass (star C * C), trace (star C * C) hC =
      ((2 * Real.pi * ∫ z, (fderiv ℝ W z v) ^ 2 : ℝ) : ℂ) := by
  let dW : 𝓢(ℝ × ℝ, ℝ) := ∂_{v} W
  have hL := (memLp_two_iff_integrable_sq_norm (dW.memLp 2 volume).aestronglyMeasurable).1
    (dW.memLp 2 volume)
  have hI : Integrable (fun z => ‖wigner D z‖ ^ 2) μ₂ := by
    simp_rw [hD]
    rw [← Measure.volume_eq_prod ℝ ℝ]
    simpa only [dW, SchwartzMap.lineDerivOp_apply_eq_fderiv, Real.norm_eq_abs, sq_abs] using hL
  obtain ⟨w, b, hw⟩ := position_basis
  have : Countable w := hw
  have h := wigner_trace_star_mul b (D.memLp 2 volume) (relative_section_schwartz D) hI
  dsimp only at h ⊢
  refine ⟨isTraceClass_star_mul_self_of_isHilbertSchmidt
    (integralKernelOp_hilbertSchmidt μ D (D.memLp 2 volume)), ?_⟩
  rw [← Measure.volume_eq_prod ℝ ℝ] at h
  simpa only [hD] using h

/-- Both weak-commutator squares for a Schwartz kernel with a real Schwartz Wigner
transform are normalized by the same 2π factor as its purity. -/
theorem schwartz_commutator_traces (K : 𝓢(ℝ × ℝ, ℂ)) (W : 𝓢(ℝ × ℝ, ℝ))
    (hW : ∀ z, (W z : ℂ) = wigner K z) :
    let Q := integralKernelOp μ (qKernel K) ((qKernel K).memLp 2 volume)
    let P := integralKernelOp μ (pKernel K) ((pKernel K).memLp 2 volume)
    (∃ hQ : IsTraceClass (star Q * Q), trace (star Q * Q) hQ =
      ((2 * Real.pi * ∫ z, (fderiv ℝ W z (0, 1)) ^ 2 : ℝ) : ℂ)) ∧
    (∃ hP : IsTraceClass (star P * P), trace (star P * P) hP =
      ((2 * Real.pi * ∫ z, (fderiv ℝ W z (1, 0)) ^ 2 : ℝ) : ℂ)) := by
  constructor
  · apply trace_kernel_sq (qKernel K) (0, 1)
    intro z
    obtain ⟨S, hS⟩ := relative_section_schwartz K z.1
    have h := wigner_position_derivative K z.1 z.2 S hS
    have hq : (qKernel K : ℝ × ℝ → ℂ) =
        fun xy : ℝ × ℝ => ((xy.1 - xy.2 : ℝ) : ℂ) * K xy := funext (qKernel_apply K)
    rw [hq, show z = (z.1, z.2) from rfl, h, norm_mul, Complex.norm_I, one_mul]
    have hd := derivative_profile W z ((0 : ℝ), (1 : ℝ))
    have he : (fun t : ℝ => wigner K (z.1, z.2 + t)) =
        (fun t : ℝ => (W (z + t • ((0 : ℝ), (1 : ℝ))) : ℂ)) := by
      funext t
      rw [hW]
      congr 1
      ext <;> simp [add_comm]
    rw [← he] at hd
    have h' : HasDerivAt (fun t : ℝ => t - z.2) 1 z.2 :=
      (hasDerivAt_id z.2).sub_const z.2
    have hc := hd.scomp_of_eq z.2 h' (show (0 : ℝ) = z.2 - z.2 by simp)
    have hf : (fun t : ℝ => wigner K (z.1, z.2 + t)) ∘ (fun t : ℝ => t - z.2) =
        fun t : ℝ => wigner K (z.1, t) := by funext t; simp
    rw [hf] at hc
    rw [hc.deriv]
    simp only [one_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · apply trace_kernel_sq (pKernel K) (1, 0)
    intro z
    rw [pKernel, wigner_smul, norm_mul, norm_neg, Complex.norm_I, one_mul]
    have hd := derivative_profile W z ((1 : ℝ), (0 : ℝ))
    have he : (fun t : ℝ => wigner K (z.1 + t, z.2)) =
        (fun t : ℝ => (W (z + t • ((1 : ℝ), (0 : ℝ))) : ℂ)) := by
      funext t
      rw [hW]
      congr 1
      ext <;> simp [add_comm]
    rw [← he] at hd
    have hc := (wigner_center_derivative K z.1 z.2).scomp_of_eq 0
      ((hasDerivAt_id (0 : ℝ)).const_add z.1) (show z.1 = z.1 + id 0 by simp)
    have hd' : HasDerivAt (fun t : ℝ => wigner K (z.1 + t, z.2))
        (wigner (∂_{((1 : ℝ), (1 : ℝ))} K : 𝓢(ℝ × ℝ, ℂ)) z) 0 := by
      simpa [Function.comp_def] using hc
    rw [hd'.unique hd]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- For every prescribed absolute mass, the constructed state's two weak commutator
squares on the position representation satisfy the operator trace bound. -/
theorem exact_wigner_mass_weak_commutator_bound {N E : ℝ} (hN : 1 ≤ N) (hE : 0 < E) :
    ∃ (K : 𝓢(ℝ × ℝ, ℂ)) (W : 𝓢(ℝ × ℝ, ℝ)),
      let ρ := integralKernelOp μ K (K.memLp 2 volume)
      let Q := integralKernelOp μ (qKernel K) ((qKernel K).memLp 2 volume)
      let P := integralKernelOp μ (pKernel K) ((pKernel K).memLp 2 volume)
      (∀ z, (W z : ℂ) = wigner K z) ∧ (∫ z, ‖W z‖) = N ∧
      (0 ≤ ρ ∧ ∃ ht : IsTraceClass ρ, trace ρ ht = 1) ∧
      FinitePhotonExpectation ρ ∧
      (∀ (f g : H₁) (hf : MemLp (fun x : ℝ => (x : ℂ) * f x) 2 μ)
        (hg : MemLp (fun x : ℝ => (x : ℂ) * g x) 2 μ),
        ⟪f, Q g⟫_ℂ = ⟪positionMul f hf, ρ g⟫_ℂ - ⟪f, ρ (positionMul g hg)⟫_ℂ) ∧
      (∀ f g : 𝓢(ℝ, ℂ), ⟪f.toLp 2 μ, P (g.toLp 2 μ)⟫_ℂ =
        ⟪(momentumTest f).toLp 2 μ, ρ (g.toLp 2 μ)⟫_ℂ -
        ⟪f.toLp 2 μ, ρ ((momentumTest g).toLp 2 μ)⟫_ℂ) ∧
      IsHilbertSchmidt Q ∧ IsHilbertSchmidt P ∧
      ∃ (hρ : IsTraceClass (ρ * ρ)) (hQ : IsTraceClass (star Q * Q))
        (hP : IsTraceClass (star P * P)),
        0 < (trace (ρ * ρ) hρ).re ∧
        (trace (star Q * Q) hQ).re + (trace (star P * P) hP).re <
          2 * E * (trace (ρ * ρ) hρ).re := by
  obtain ⟨s, hs, m, a, r, _, k, _, d, _, t, _, hK, hstate, hmass, hpos, hgrad⟩ :=
    exact_wigner_mass_state hN hE
  let K₀ := thermalPacketKernel (k := k) s (packetSum a r) d t
  obtain ⟨K, hKr⟩ := thermal_packet_kernel_schwartz (k := k) (zero_lt_one.trans hs) a r d t
  have hKeq : (K : ℝ × ℝ → ℂ) = K₀ := funext hKr
  obtain ⟨W, hW⟩ := profile_schwartz (k := k) (zero_lt_one.trans hs) a r d t
  have hWF : (W : ℝ × ℝ → ℝ) = fun z => (wigner K₀ z).re := by
    funext z
    exact (congrArg Complex.re (hW z))
  have hW' (z : ℝ × ℝ) : (W z : ℂ) = wigner K z := by rw [hKeq]; exact hW z
  have hEq : integralKernelOp μ K (K.memLp 2 volume) = integralKernelOp μ K₀ hK :=
    integralKernelOp_congr_ae μ _ hK (.of_forall hKr)
  obtain ⟨hρ, hpur⟩ := thermal_packet_purity (zero_lt_one.trans hs) a r d t hK hstate.1
  have hhρ : ∃ h : IsTraceClass ((integralKernelOp μ K (K.memLp 2 volume)) *
        (integralKernelOp μ K (K.memLp 2 volume))),
      trace _ h = ((2 * Real.pi * ∫ z, (W z) ^ 2 : ℝ) : ℂ) := by
    rw [hEq]
    refine ⟨hρ, ?_⟩
    rw [hpur, Measure.volume_eq_prod ℝ ℝ]
    rw [hWF]
  obtain ⟨hρ', hρeq⟩ := hhρ
  obtain ⟨⟨hQ, hQeq⟩, ⟨hP, hPeq⟩⟩ := schwartz_commutator_traces K W hW'
  refine ⟨K, W, hW', ?_, ?_, schwartz_kernel_finite_photon_expectation K, ?_, ?_,
    integralKernelOp_hilbertSchmidt μ _ _, integralKernelOp_hilbertSchmidt μ _ _,
    hρ', hQ, hP, ?_, ?_⟩
  · rw [hWF]
    exact hmass
  · rw [hEq]
    exact hstate
  · intro f g hf hg
    have he : (qKernel K : ℝ × ℝ → ℂ) = fun xy : ℝ × ℝ =>
        ((xy.1 - xy.2 : ℝ) : ℂ) * K xy := funext (qKernel_apply K)
    have hQmem : MemLp (fun xy : ℝ × ℝ => ((xy.1 - xy.2 : ℝ) : ℂ) * K xy) 2 μ₂ :=
      he ▸ (qKernel K).memLp 2 volume
    have hop := integralKernelOp_congr_ae μ ((qKernel K).memLp 2 volume) hQmem
      (.of_forall (qKernel_apply K))
    rw [hop]
    exact position_commutator_kernel (K.memLp 2 volume) hQmem f g hf hg
  · exact momentum_commutator_kernel K
  · rw [hρeq, Complex.ofReal_re, hWF]
    exact mul_pos (by positivity) hpos
  · rw [hQeq, hPeq, hρeq]
    simp only [Complex.ofReal_re]
    change _ < 2 * E * (2 * Real.pi * ∫ z, (W z) ^ 2)
    have hgrad' :
        (∫ z, (fderiv ℝ W z (1, 0)) ^ 2) + (∫ z, (fderiv ℝ W z (0, 1)) ^ 2) <
          2 * E * ∫ z, (W z) ^ 2 := by
      rw [hWF]
      simpa only [Fin.sum_univ_two, quadratureDirections, Matrix.cons_val_zero,
        Matrix.cons_val_one] using hgrad
    nlinarith [mul_lt_mul_of_pos_left hgrad' (show 0 < 2 * Real.pi by positivity)]

end D5.S3.Quantum.Analysis.Wigner
