/- GID: D5/S3/Quantum/Analysis/Wigner/SmallQCSProfiles
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/Wigner/SmallQCSProfiles
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact phase-space mass and vanishing gradient ratio for Gaussian and packet mixtures. -/

import D5.S3.Quantum.Analysis.Wigner.PacketPureState
import D5.S3.Quantum.Analysis.Wigner.ThermalState
import OmegaBuild.Commands

/-! # Exact mass in the Gaussian and packet mixture -/

compile_only_with_mathlib

noncomputable section

open MeasureTheory Set
open scoped BigOperators ComplexConjugate SchwartzMap

set_option autoImplicit false

namespace D5.S3.Quantum.Analysis.Wigner

/-- The thermal Wigner profile is Schwartz in the two real quadratures. -/
theorem thermalProfile_schwartz {s : ℝ} (hs : 0 < s) :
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

/-- The real-quadrature mixture with k equally weighted position displacements. -/
def thermalPacketProfile {k : ℕ} (thermal packet : (ℝ × ℝ) → ℝ) (d t : ℝ)
    (z : ℝ × ℝ) : ℝ :=
  let b : Fin (k + 1) → ℝ := Fin.cons 1 (fun _ => 0)
  let c : Fin (k + 1) → ℝ := Fin.cons (1 / 2) (fun _ => 1 / (2 * (k : ℝ)))
  ∑ i, ((1 - t) * b i + t * c i) *
    Fin.cons (α := fun _ => (ℝ × ℝ) → ℝ) thermal (fun _ => packet) i (z - (d * (i.val : ℝ), 0))

/-- Translate the row and column coordinates of a position kernel by the same amount. -/
def positionTranslatedKernel (b : ℝ) (K : ℝ × ℝ → ℂ) (xy : ℝ × ℝ) : ℂ :=
  K (xy.1 - b, xy.2 - b)

private theorem translate_section (b : ℝ) (K : ℝ × ℝ → ℂ) (z : ℝ × ℝ) (u : ℝ) :
    positionTranslatedKernel b K (z.1 - u / 2, z.1 + u / 2) =
      K ((z - (b, 0)).1 - u / 2, (z - (b, 0)).1 + u / 2) := by
  unfold positionTranslatedKernel
  change K (z.1 - u / 2 - b, z.1 + u / 2 - b) =
    K (z.1 - b - u / 2, z.1 - b + u / 2)
  congr 2 <;> ring

private theorem wigner_translate (b : ℝ) (K : ℝ × ℝ → ℂ) (z : ℝ × ℝ) :
    wigner (positionTranslatedKernel b K) z = wigner K (z - (b, 0)) := by
  unfold wigner
  simp only [translate_section, Prod.snd_sub, sub_zero]

private theorem thermal_section_integrable {s : ℝ} (hs : 0 < s) (z : ℝ × ℝ) :
    Integrable (fun u : ℝ => Complex.exp (Complex.I * (z.2 : ℂ) * u) *
      thermalKernel s (z.1 - u / 2, z.1 + u / 2)) := by
  by_contra h
  have hz := thermalKernel_wigner hs z
  unfold wigner at hz
  rw [integral_undef h, mul_zero, eq_comm, Complex.ofReal_eq_zero] at hz
  unfold thermalProfile at hz
  exact (show 0 < (Real.pi * s)⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / s) by positivity).ne' hz

/-- The mixed position kernel for the same affine weights and translations as the real profile. -/
def thermalPacketKernel {k : ℕ} (s : ℝ) (ψ : ℝ → ℂ) (d t : ℝ)
    (xy : ℝ × ℝ) : ℂ :=
  let b : Fin (k + 1) → ℝ := Fin.cons 1 (fun _ => 0)
  let c : Fin (k + 1) → ℝ := Fin.cons (1 / 2) (fun _ => 1 / (2 * (k : ℝ)))
  ∑ i, (((1 - t) * b i + t * c i : ℝ) : ℂ) *
    positionTranslatedKernel (d * (i.val : ℝ))
      (Fin.cons (α := fun _ => (ℝ × ℝ) → ℂ) (thermalKernel s) (fun _ => pureKernel ψ) i) xy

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

theorem wigner_thermalPacketKernel {k m : ℕ} {s : ℝ} (hs : 0 < s) (a : Fin m → ℝ)
    (r d t : ℝ) (z : ℝ × ℝ) :
    wigner (thermalPacketKernel (k := k) s (packetSum a r) d t) z =
      (thermalPacketProfile (k := k) (thermalProfile s)
        (fun w => (wigner (pureKernel (packetSum a r)) w).re) d t z : ℂ) := by
  classical
  let K : Fin (k + 1) → ℝ × ℝ → ℂ :=
    Fin.cons (α := fun _ => ℝ × ℝ → ℂ) (thermalKernel s)
      (fun _ => pureKernel (packetSum a r))
  let W : Fin (k + 1) → ℝ × ℝ → ℝ :=
    Fin.cons (α := fun _ => ℝ × ℝ → ℝ) (thermalProfile s)
      (fun _ z => (wigner (pureKernel (packetSum a r)) z).re)
  let shift (i : Fin (k + 1)) := d * (i.val : ℝ)
  let weight (i : Fin (k + 1)) := (1 - t) * Fin.cons (α := fun _ => ℝ) 1 (fun _ => 0) i +
    t * Fin.cons (α := fun _ => ℝ) (1 / 2) (fun _ => 1 / (2 * (k : ℝ))) i
  have hw (i : Fin (k + 1)) (w : ℝ × ℝ) : wigner (K i) w = (W i w : ℂ) := by
    cases i using Fin.cases with
    | zero => exact thermalKernel_wigner hs w
    | succ i => exact (wigner_packet_sum_real a r w).symm
  have hi (i : Fin (k + 1)) (w : ℝ × ℝ) :
      Integrable (fun u : ℝ => Complex.exp (Complex.I * (w.2 : ℂ) * u) *
        K i (w.1 - u / 2, w.1 + u / 2)) := by
    cases i using Fin.cases with
    | zero => exact thermal_section_integrable hs w
    | succ i => exact integrable_packet_sum_integrand a r w
  let G (i : Fin (k + 1)) (u : ℝ) :=
    Complex.exp (Complex.I * (z.2 : ℂ) * u) *
      positionTranslatedKernel (shift i) (K i) (z.1 - u / 2, z.1 + u / 2)
  have hG (i : Fin (k + 1)) : Integrable (G i) := by
    have hg (u : ℝ) : G i u =
        Complex.exp (Complex.I * ((z - (shift i, 0)).2 : ℂ) * u) *
          K i ((z - (shift i, 0)).1 - u / 2, (z - (shift i, 0)).1 + u / 2) := by
      unfold G
      rw [translate_section, Prod.snd_sub, sub_zero]
    exact (hi i (z - (shift i, 0))).congr (.of_forall fun u => (hg u).symm)
  have hsum :
      wigner (thermalPacketKernel (k := k) s (packetSum a r) d t) z =
        ∑ i, (weight i : ℂ) *
          wigner (positionTranslatedKernel (shift i) (K i)) z := by
    have hpt (u : ℝ) : Complex.exp (Complex.I * (z.2 : ℂ) * u) *
        thermalPacketKernel (k := k) s (packetSum a r) d t (z.1 - u / 2, z.1 + u / 2) =
          ∑ i, (weight i : ℂ) * G i u := by
      change Complex.exp (Complex.I * (z.2 : ℂ) * u) * ∑ i,
          (weight i : ℂ) * positionTranslatedKernel (shift i) (K i)
            (z.1 - u / 2, z.1 + u / 2) = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    unfold wigner
    simp_rw [hpt]
    rw [integral_finsetSum _ (fun i _ => (hG i).const_mul _)]
    simp_rw [integral_const_mul]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [hsum]
  simp_rw [wigner_translate, hw, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  rfl

/-- At every mass N ≥ 1, these kernel transforms admit a translated mixture with exact
absolute mass and arbitrarily small squared gradient relative to the squared profile. -/
theorem thermal_packet_exact_profile {N E : ℝ} (hN : 1 ≤ N) (hE : 0 < E) :
    ∃ (s : ℝ) (_ : 1 < s) (m : ℕ) (a : Fin m → ℝ) (r : ℝ) (_ : ‖packetSumVector a r‖ = 1)
      (k : ℕ) (_ : 0 < k) (d : ℝ) (_ : 0 < d) (t : ℝ) (_ : t ∈ Icc (0 : ℝ) 1),
      let F := fun z => (wigner (thermalPacketKernel (k := k) s (packetSum a r) d t) z).re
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
  have hkernel : (fun z => (wigner (thermalPacketKernel (k := k) s (packetSum a r) d t) z).re) =
      thermalPacketProfile (k := k) T P d t := by
    funext z
    rw [wigner_thermalPacketKernel hs', Complex.ofReal_re, ht, hp]
  rw [hkernel, hmix]
  exact hF

end D5.S3.Quantum.Analysis.Wigner
