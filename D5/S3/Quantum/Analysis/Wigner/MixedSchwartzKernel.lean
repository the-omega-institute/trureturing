/- GID: D5/S3/Quantum/Analysis/Wigner/MixedSchwartzKernel
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/Wigner/MixedSchwartzKernel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Joint Schwartz regularity of the exact mixed position kernel. -/

import D5.S3.Quantum.Analysis.Wigner.SmallQCSProfiles
import OmegaBuild.Commands

/-! # Joint Schwartz regularity in both position variables -/

compile_only_with_mathlib

set_option autoImplicit false

noncomputable section

open scoped ComplexConjugate SchwartzMap

namespace D5.S3.Quantum.Analysis.Wigner

private theorem gaussian_pair_schwartz {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (c : ℝ × ℝ) (C : ℝ) :
    ∃ F : 𝓢(ℝ × ℝ, ℂ), ∀ z, F z =
      ((C * Real.exp (-a * (z.1 - c.1) ^ 2 - b * (z.2 - c.2) ^ 2) : ℝ) : ℂ) := by
  let V := WithLp 2 (ℝ × ℝ)
  let e : (ℝ × ℝ) ≃L[ℝ] V := (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm
  let scale (r : ℝ) (hr : 0 < r) : ℝ ≃L[ℝ] ℝ :=
    (LinearEquiv.smulOfNeZero ℝ ℝ (Real.sqrt (2 * r)) (by positivity)).toContinuousLinearEquiv
  let s := ((scale a ha).prodCongr (scale b hb)).trans e
  let shift (z : ℝ × ℝ) := z - c
  have hm : shift.HasTemperateGrowth :=
    (ContinuousLinearMap.id ℝ (ℝ × ℝ)).hasTemperateGrowth.sub
      (Function.HasTemperateGrowth.const c)
  have hi : AntilipschitzWith 1 shift := by
    apply Isometry.antilipschitzWith
    intro x y
    simp only [edist_dist, dist_eq_norm, shift, sub_sub_sub_cancel_right]
  obtain ⟨g, hg⟩ := GaussianSchwartz.exists_gaussian_schwartz V
  refine ⟨SchwartzMap.postcompCLM Complex.ofRealCLM
    (C • SchwartzMap.compCLMOfAntilipschitz ℝ hm hi
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℝ s g)), ?_⟩
  intro z
  rw [SchwartzMap.postcompCLM_apply]
  change ((C * g (s (shift z)) : ℝ) : ℂ) = _
  rw [Complex.ofReal_inj, hg, WithLp.prod_norm_sq_eq_of_L2]
  change C * Real.exp (-2⁻¹ * (‖Real.sqrt (2 * a) * (z.1 - c.1)‖ ^ 2 +
    ‖Real.sqrt (2 * b) * (z.2 - c.2)‖ ^ 2)) = _
  simp only [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * a),
    Real.sq_sqrt (by positivity : 0 ≤ 2 * b)]
  congr 2
  ring

private theorem cross_kernel_schwartz (a b : ℝ) :
    ∃ F : 𝓢(ℝ × ℝ, ℂ), ∀ xy, F xy = crossKernel a b xy := by
  obtain ⟨F, hF⟩ := gaussian_pair_schwartz
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (a, b)
      ((Real.sqrt (Real.sqrt Real.pi))⁻¹ ^ 2)
  refine ⟨F, fun ⟨x, y⟩ => ?_⟩
  rw [hF]
  simp only [crossKernel, packet, Complex.ofReal_inj]
  have h : -(1 / 2 : ℝ) * (x - a) ^ 2 - (1 / 2) * (y - b) ^ 2 =
      -(x - a) ^ 2 / 2 + -(y - b) ^ 2 / 2 := by ring
  rw [h, Real.exp_add]
  ring

private def positionToMidpoint : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun xy => ((xy.1 + xy.2) / 2, xy.2 - xy.1)
      invFun := fun qu => (qu.1 - qu.2 / 2, qu.1 + qu.2 / 2)
      left_inv := by intro x; ext <;> dsimp <;> ring
      right_inv := by intro x; ext <;> dsimp <;> ring
      map_add' := by intros; ext <;> dsimp <;> ring
      map_smul' := by intros; ext <;> dsimp <;> ring }

private theorem thermal_kernel_schwartz {s : ℝ} (hs : 0 < s) :
    ∃ F : 𝓢(ℝ × ℝ, ℂ), ∀ xy, F xy = thermalKernel s xy := by
  obtain ⟨F, hF⟩ := gaussian_pair_schwartz (one_div_pos.mpr hs)
    (show 0 < s / 4 by positivity) (0, 0) (Real.sqrt (Real.pi * s))⁻¹
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ positionToMidpoint F, ?_⟩
  intro xy
  change F (positionToMidpoint xy) = _
  rw [hF]
  simp only [thermalKernel, Complex.ofReal_inj]
  change _ * Real.exp (-(1 / s) * ((xy.1 + xy.2) / 2 - 0) ^ 2 -
    (s / 4) * (xy.2 - xy.1 - 0) ^ 2) = _
  congr 2
  ring

private theorem packet_kernel_schwartz {m : ℕ} (a : Fin m → ℝ) (r : ℝ) :
    ∃ F : 𝓢(ℝ × ℝ, ℂ), ∀ xy, F xy = pureKernel (packetSum a r) xy := by
  choose f hf using fun i j : Fin m => cross_kernel_schwartz (a i) (a j)
  refine ⟨(r : ℂ) ^ 2 • ∑ i, ∑ j, f i j, fun xy => ?_⟩
  simp only [smul_apply, sum_apply, hf, smul_eq_mul, pureKernel, packetSum, crossKernel,
    Complex.conj_ofReal]
  simp only [Complex.ofReal_mul, Complex.ofReal_sum]
  let A (i : Fin m) : ℂ := packet (a i) xy.1
  let B (i : Fin m) : ℂ := packet (a i) xy.2
  change (r : ℂ) ^ 2 * (∑ i, ∑ j, A i * B j) =
    ((r : ℂ) * ∑ i, A i) * ((r : ℂ) * ∑ j, B j)
  rw [show ((r : ℂ) * ∑ i, A i) * ((r : ℂ) * ∑ j, B j) =
    (r : ℂ) ^ 2 * ((∑ i, A i) * ∑ j, B j) by ring, Finset.sum_mul]
  simp_rw [Finset.mul_sum]

private def shiftKernel (b : ℝ) (F : 𝓢(ℝ × ℝ, ℂ)) : 𝓢(ℝ × ℝ, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ
    ((ContinuousLinearMap.id ℝ (ℝ × ℝ)).hasTemperateGrowth.sub
      (Function.HasTemperateGrowth.const (b, b)))
    (show AntilipschitzWith 1 (fun z : ℝ × ℝ => z - (b, b)) from
      Isometry.antilipschitzWith (by
        intro x y
        simp only [edist_dist, dist_eq_norm, sub_sub_sub_cancel_right])) F

/-- The explicit mixed kernel is jointly Schwartz in the two position variables. -/
theorem thermal_packet_kernel_schwartz {k m : ℕ} {s : ℝ} (hs : 0 < s) (a : Fin m → ℝ)
    (r d t : ℝ) :
    ∃ F : 𝓢(ℝ × ℝ, ℂ), ∀ xy, F xy = thermalPacketKernel (k := k) s (packetSum a r) d t xy := by
  let K := Fin.cons (α := fun _ => ℝ × ℝ → ℂ) (thermalKernel s)
    (fun _ : Fin k => pureKernel (packetSum a r))
  let w (i : Fin (k + 1)) := (1 - t) * Fin.cons (α := fun _ => ℝ) 1 (fun _ => 0) i +
    t * Fin.cons (α := fun _ => ℝ) (1 / 2) (fun _ => 1 / (2 * (k : ℝ))) i
  have h (i : Fin (k + 1)) : ∃ F : 𝓢(ℝ × ℝ, ℂ), ∀ xy, F xy = K i xy := by
    cases i using Fin.cases with
    | zero => exact thermal_kernel_schwartz hs
    | succ i => exact packet_kernel_schwartz a r
  choose f hf using h
  refine ⟨∑ i, (w i : ℂ) • shiftKernel (d * (i.val : ℝ)) (f i), ?_⟩
  intro xy
  simp only [sum_apply, smul_apply, smul_eq_mul]
  change (∑ i, (w i : ℂ) * f i (xy - (d * (i.val : ℝ), d * (i.val : ℝ)))) = _
  simp_rw [hf]
  rfl

end D5.S3.Quantum.Analysis.Wigner
