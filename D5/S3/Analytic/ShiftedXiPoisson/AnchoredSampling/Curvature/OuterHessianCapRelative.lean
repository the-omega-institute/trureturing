/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/OuterHessianCapRelative
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/OuterHessianCapRelative
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Deriv.CompMul]
   utility: none
   digest: The normalized outer Hessian admits a relative cap bound uniform up to collision. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-! Uniform relative cap control for the normalized outer cost. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.OuterHessianCapRelative

private theorem product_hessian_relative {f w : ℝ → ℝ} {x C δ : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hw : ContDiffAt ℝ 2 w x)
    (hfPos : 0 < f x) (hδ : 0 ≤ δ)
    (hFirst : deriv f x ^ 2 ≤ f x * iteratedDeriv 2 f x)
    (hValue : f x ≤ C * iteratedDeriv 2 f x)
    (hw0 : |w x - 1| ≤ δ) (hw1 : |deriv w x| ≤ δ)
    (hw2 : |iteratedDeriv 2 w x| ≤ δ) :
    |iteratedDeriv 2 (w * f) x - iteratedDeriv 2 f x| ≤
      (2+2*C)*δ*iteratedDeriv 2 f x := by
  let H := iteratedDeriv 2 f x
  have hH : 0 ≤ H := nonneg_of_mul_nonneg_right
    ((sq_nonneg (deriv f x)).trans hFirst) hfPos
  have hDeriv : 2 * |deriv f x| ≤ f x + H := by
    apply (mul_le_mul_iff_right₀ hfPos).mp
    have hsq := sq_nonneg (|deriv f x| - f x)
    rw [sub_sq, sq_abs] at hsq
    nlinarith only [hsq,hFirst]
  have hRule : iteratedDeriv 2 (w * f) x =
      w x * H + 2 * deriv w x * deriv f x + iteratedDeriv 2 w x * f x := by
    rw [iteratedDeriv_mul hw hf]
    norm_num [Finset.sum_range_succ, iteratedDeriv_one, iteratedDeriv_zero, H]
  have hDifference :
      w x * H + 2 * deriv w x * deriv f x + iteratedDeriv 2 w x * f x - H =
        (w x - 1) * H + (2 * deriv w x) * deriv f x + iteratedDeriv 2 w x * f x := by ring
  rw [hRule]
  change |w x * H + 2 * deriv w x * deriv f x + iteratedDeriv 2 w x * f x - H| ≤ _
  rw [hDifference]
  calc
    _ ≤ |(w x - 1) * H| + |(2 * deriv w x) * deriv f x| +
        |iteratedDeriv 2 w x * f x| := (abs_add_le _ _).trans
          (add_le_add_left (abs_add_le _ _) _)
    _ = |w x - 1| * H + |deriv w x| * (2*|deriv f x|) + |iteratedDeriv 2 w x| * f x := by
      simp only [abs_mul, abs_of_nonneg hH, abs_of_pos hfPos, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      ring
    _ ≤ δ * H + δ * (f x + H) + δ * f x := by
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hw0 hH)
        (mul_le_mul hw1 hDeriv (by positivity) hδ)) (mul_le_mul_of_nonneg_right hw2 hfPos.le)
    _ ≤ δ * H + δ * (C*H + H) + δ * (C*H) := by
      gcongr
    _ = _ := by dsimp [H]; ring

private def outerCoefficient (c : ℝ) (z : ℝ × ℝ) : ℝ :=
  (4*z.2 + c*(z.1^2-z.1*z.2-z.2^2)) / ((2-c*z.2)*(2-c*z.1-c*z.2))

private theorem outer_cap_factor {c u v : ℝ}
    (hv : v ≠ 0) (hg : v - u ≠ 0) (hcv : 2 - c * v ≠ 0) (hs : 2 - c * u - c * v ≠ 0) :
    normalizeCost 0 0 1 c (u,v) =
      (1+c*outerCoefficient c (u,v)) * limitingCost 0 0 1 (u,v) := by
  unfold normalizeCost limitingCost outerCoefficient
  dsimp only
  field_simp [hv, hg, hcv, hs]
  ring

private theorem outer_log_derivatives {u v : ℝ} (hv : 0 < v)
    (hg : 0 < v - u) (d : ℝ × ℝ) :
    let F := fun t : ℝ => Real.exp (-2 * Real.log (v + t*d.2) -
      Real.log ((v-u) + t*(d.2-d.1)))
    let L := -2*d.2/v - (d.2-d.1)/(v-u)
    let Q := 2*(d.2/v)^2 + ((d.2-d.1)/(v-u))^2
    deriv F 0 = F 0 * L ∧ iteratedDeriv 2 F 0 = F 0*(L^2+Q) := by
  intro F L Q
  let A := fun t : ℝ => v + t*d.2
  let B := fun t : ℝ => (v-u) + t*(d.2-d.1)
  let J := fun t : ℝ => -2*Real.log (A t)-Real.log (B t)
  let J₁ := fun t : ℝ => -2*(d.2/A t)-(d.2-d.1)/B t
  have hA (t : ℝ) : HasDerivAt A d.2 t := by
    convert (hasDerivAt_const t v).add ((hasDerivAt_id t).mul_const d.2) using 1 <;>
      simp [A, Pi.add_def]
  have hB (t : ℝ) : HasDerivAt B (d.2-d.1) t := by
    convert (hasDerivAt_const t (v - u)).add ((hasDerivAt_id t).mul_const (d.2 - d.1)) using 1 <;>
      simp [B, Pi.add_def]
  have hJ (t : ℝ) (ha : A t ≠ 0) (hb : B t ≠ 0) : HasDerivAt J (J₁ t) t :=
    (((hA t).log ha).const_mul (-2)).sub ((hB t).log hb)
  have hA0 : A 0 ≠ 0 := by simpa [A] using hv.ne'
  have hB0 : B 0 ≠ 0 := by simpa [B] using hg.ne'
  have hJ0 : HasDerivAt J L 0 := by
    convert hJ 0 hA0 hB0 using 1
    dsimp [J₁, A, B, L]
    ring
  have hFirst : HasDerivAt F (F 0 * L) 0 := hJ0.exp
  refine ⟨hFirst.deriv, ?_⟩
  have hA' := (hA 0).continuousAt.eventually_ne hA0
  have hB' := (hB 0).continuousAt.eventually_ne hB0
  have hDeriv : deriv F =ᶠ[𝓝 0] (fun t => F t * J₁ t) := by
    filter_upwards [hA', hB'] with t ha hb
    exact ((hJ t ha hb).exp).deriv
  have hJ₁ : HasDerivAt J₁ Q 0 := by
    have hX := ((hasDerivAt_const (0:ℝ) d.2).div (hA 0) hA0).const_mul (-2)
    have hY := (hasDerivAt_const (0:ℝ) (d.2-d.1)).div (hB 0) hB0
    convert hX.sub hY using 1
    dsimp [Q,A,B]
    field_simp [hv.ne', hg.ne']
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_one, hDeriv.deriv_eq]
  change deriv (F * J₁) 0 = _
  rw [(hFirst.mul hJ₁).deriv]
  have hJ₁0 : J₁ 0 = L := by dsimp [J₁,A,B,L]; ring
  rw [hJ₁0]
  ring

private theorem outer_limit_hessian_controls_value {u v : ℝ}
    (hu : 0 ≤ u) (huv : u < v) (hv₁ : v ≤ 1)
    (d : ℝ × ℝ) (hd : euclideanSquare d = 1) :
    let F := fun t : ℝ => limitingCost 0 0 1 (t • d + (u,v))
    0 < F 0 ∧
      deriv F 0 ^ 2 ≤ F 0 * iteratedDeriv 2 F 0 ∧
      F 0 ≤ 2 * iteratedDeriv 2 F 0 := by
  intro F
  have hv := hu.trans_lt huv
  have hg := sub_pos.mpr huv
  let A := fun t : ℝ => v + t*d.2
  let B := fun t : ℝ => (v-u) + t*(d.2-d.1)
  let E := fun t : ℝ => Real.exp (-2 * Real.log (A t) - Real.log (B t))
  have hA : Continuous A := by unfold A; fun_prop
  have hB : Continuous B := by unfold B; fun_prop
  have hA' : ∀ᶠ t in 𝓝 (0:ℝ), 0 < A t :=
    (continuousAt_const (y := (0:ℝ))).eventually_lt hA.continuousAt (by simpa [A] using hv)
  have hB' : ∀ᶠ t in 𝓝 (0:ℝ), 0 < B t :=
    (continuousAt_const (y := (0:ℝ))).eventually_lt hB.continuousAt (by simpa [B] using hg)
  have hEq : E =ᶠ[𝓝 0] F := by
    filter_upwards [hA',hB'] with t ha hb
    have hGap : (t*d.2+v)-(t*d.1+u) = B t := by dsimp [B]; ring
    have hV : t*d.2+v = A t := by dsimp [A]; ring
    unfold E F limitingCost
    simp only [zero_mul, zero_div, zero_add, one_div]
    change _ = (((t*d.2+v)^2) * ((t*d.2+v)-(t*d.1+u)))⁻¹
    rw [hGap,hV,Real.exp_sub,show (-2:ℝ)*Real.log (A t) = -(Real.log ((A t)^2)) by
      rw [Real.log_pow]; push_cast; ring,
      Real.exp_neg,Real.exp_log (sq_pos_of_pos ha),Real.exp_log hb]
    rw [div_eq_mul_inv, mul_inv_rev, mul_comm]
  have hFun : E 0 = F 0 := hEq.eq_of_nhds
  have hD := hEq.deriv_eq
  have hDD := hEq.iteratedDeriv_eq 2
  rw [← hFun, ← hD, ← hDD]
  have ⟨hOne, hTwo⟩ := outer_log_derivatives hv hg d
  change deriv E 0 = _ at hOne
  change iteratedDeriv 2 E 0 = _ at hTwo
  rw [hOne,hTwo]
  have hPositive : 0 < E 0 := Real.exp_pos _
  refine ⟨hPositive, ?_, ?_⟩
  · have hN : 0 ≤ 2*(d.2/v)^2 + ((d.2-d.1)/(v-u))^2 := by positivity
    have hNN := mul_nonneg (sq_nonneg (E 0)) hN
    nlinarith only [hNN]
  · have hvg₁ : v-u ≤ 1 := by linarith
    have hY : d.2^2 ≤ (d.2/v)^2 := by
      have h := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 2) hv.le hv₁) (sq_nonneg (d.2/v))
      simpa only [← mul_pow, div_mul_cancel₀ _ hv.ne', mul_one] using h
    have hG : (d.2-d.1)^2 ≤ ((d.2-d.1)/(v-u))^2 := by
      have h := mul_le_mul_of_nonneg_left (pow_le_one₀ (n := 2) hg.le hvg₁)
        (sq_nonneg ((d.2 - d.1) / (v - u)))
      simpa only [← mul_pow, div_mul_cancel₀ _ hg.ne', mul_one] using h
    have hOne : 1 ≤ 2*(2*(d.2/v)^2 + ((d.2-d.1)/(v-u))^2) := by
      unfold euclideanSquare at hd
      nlinarith only [hd,hY,hG,sq_nonneg (d.1-2*d.2),sq_nonneg d.2]
    have hProd := mul_le_mul_of_nonneg_left hOne hPositive.le
    have hMul := mul_nonneg hPositive.le (sq_nonneg (-2*d.2/v-(d.2-d.1)/(v-u)))
    nlinarith only [hProd,hMul]

private theorem bounded_depth_line_jet {W : Set (ℝ × (ℝ × ℝ))}
    (hW : IsOpen W) {F : ℝ × (ℝ × ℝ) → ℝ} (hF : ContDiffOn ℝ 2 F W)
    {K : Set ((ℝ × (ℝ × ℝ)) × (ℝ × ℝ))} (hK : IsCompact K)
    (hKW : ∀ p ∈ K, p.1 ∈ W) :
    ∃ M ≥ 0, ∀ p ∈ K,
      let f := fun t : ℝ => F (t • (0,p.2) + p.1)
      |f 0| ≤ M ∧ |deriv f 0| ≤ M ∧ |iteratedDeriv 2 f 0| ≤ M := by
  let f0 := fun p : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => F p.1
  let f1 := fun p : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) => fderiv ℝ F p.1 (0,p.2)
  let f2 := fun p : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) =>
    iteratedFDeriv ℝ 2 F p.1 (fun _ => (0,p.2))
  have hAt (p : (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)) (hp : p ∈ K) :=
    (hF _ (hKW p hp)).contDiffAt (hW.mem_nhds (hKW p hp))
  have hc0 : ContinuousOn f0 K := hF.continuousOn.comp continuous_fst.continuousOn hKW
  have hc1 : ContinuousOn f1 K := by
    intro p hp
    have hg := ((hAt p hp).continuousAt_fderiv (by norm_num)).comp (x := p)
      continuous_fst.continuousAt
    exact (hg.clm_apply (by fun_prop)).continuousWithinAt
  have hc2 : ContinuousOn f2 K := by
    intro p hp
    exact (directionalHessian_continuousAt (hAt p hp)).continuousWithinAt
  let B := fun p => |f0 p| + |f1 p| + |f2 p|
  have hB : ContinuousOn B K := (hc0.abs.add hc1.abs).add hc2.abs
  obtain ⟨m, hm⟩ := hK.bddAbove_image hB
  refine ⟨max m 0, le_max_right _ _, ?_⟩
  intro p hp f
  have h0 : f 0 = f0 p := by
    change F ((0:ℝ) • ((0:ℝ),p.2) + p.1) = F p.1
    rw [zero_smul,zero_add]
  have hline : HasDerivAt (fun t : ℝ => t • ((0:ℝ),p.2) + p.1) (0,p.2) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const ((0:ℝ),p.2)).add_const p.1)
  have h1 : deriv f 0 = f1 p := by
    have ht : HasFDerivAt F (fderiv ℝ F p.1) ((fun t : ℝ => t • ((0:ℝ),p.2) + p.1) 0) := by
      simpa using ((hAt p hp).differentiableAt (by norm_num)).hasFDerivAt
    exact (ht.comp_hasDerivAt 0 hline).deriv
  have h2 : iteratedDeriv 2 f 0 = f2 p := line_second_eq_second_frechet hW hF (hKW p hp) _
  have hUpper : B p ≤ max m 0 := (hm ⟨p,hp,rfl⟩).trans (le_max_left _ _)
  rw [h0,h1,h2]
  dsimp [B] at hUpper
  exact ⟨by linarith [abs_nonneg (f1 p), abs_nonneg (f2 p)],
    by linarith [abs_nonneg (f0 p), abs_nonneg (f2 p)],
    by linarith [abs_nonneg (f0 p), abs_nonneg (f1 p)]⟩

private theorem outer_coefficient_uniform {b : ℝ} (hb : b < 1) :
    ∃ M ≥ 0, ∀ {c u v : ℝ}, c ∈ Icc 0 b → u ∈ Icc 0 1 → v ∈ Icc 0 1 →
      ∀ d : ℝ × ℝ, euclideanSquare d = 1 →
      let G := fun t : ℝ => outerCoefficient c (t • d + (u,v))
      |G 0| ≤ M ∧ |deriv G 0| ≤ M ∧ |iteratedDeriv 2 G 0| ≤ M := by
  let D := fun p : ℝ × (ℝ × ℝ) =>
    (2-p.1*p.2.2)*(2-p.1*p.2.1-p.1*p.2.2)
  let W := {p | D p ≠ 0}
  let K := (Icc (0:ℝ) b ×ˢ (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1)) ×ˢ
    (Icc (-1:ℝ) 1 ×ˢ Icc (-1:ℝ) 1)
  have hD : Continuous D := by dsimp [D]; fun_prop
  have hW : IsOpen W := isOpen_ne.preimage hD
  have hSmooth : ContDiffOn ℝ 2 (fun p : ℝ × (ℝ × ℝ) => outerCoefficient p.1 p.2) W := by
    intro p hp
    change D p ≠ 0 at hp
    dsimp [D] at hp
    apply ContDiffAt.contDiffWithinAt
    unfold outerCoefficient
    fun_prop (disch := exact hp)
  have hK : IsCompact K :=
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).prod
      (isCompact_Icc.prod isCompact_Icc)
  have hKW : ∀ p ∈ K, p.1 ∈ W := by
    intro p hp
    have hc : p.1.1 ∈ Icc (0:ℝ) b := hp.1.1
    have hu : p.1.2.1 ∈ Icc (0:ℝ) 1 := hp.1.2.1
    have hv : p.1.2.2 ∈ Icc (0:ℝ) 1 := hp.1.2.2
    have hcu := mul_le_of_le_one_right hc.1 hu.2
    have hcv := mul_le_of_le_one_right hc.1 hv.2
    exact mul_ne_zero (by linarith [hc.2]) (by linarith [hc.2])
  obtain ⟨M,hM,hAll⟩ := bounded_depth_line_jet hW hSmooth hK hKW
  refine ⟨M,hM,?_⟩
  intro c u v hc hu hv d hd
  unfold euclideanSquare at hd
  have hx : d.1 ∈ Icc (-1:ℝ) 1 := by
    change -1 ≤ d.1 ∧ d.1 ≤ 1
    exact abs_le.mp (by
      have hx2 : d.1^2 ≤ 1 := by nlinarith only [hd,sq_nonneg d.2]
      exact (sq_le_sq.mp (show d.1^2 ≤ (1:ℝ)^2 by simpa using hx2)).trans_eq abs_one)
  have hy : d.2 ∈ Icc (-1:ℝ) 1 := by
    change -1 ≤ d.2 ∧ d.2 ≤ 1
    exact abs_le.mp (by
      have hy2 : d.2^2 ≤ 1 := by nlinarith only [hd,sq_nonneg d.1]
      exact (sq_le_sq.mp (show d.2^2 ≤ (1:ℝ)^2 by simpa using hy2)).trans_eq abs_one)
  have h := hAll ((c,(u,v)),d) ⟨⟨hc,hu,hv⟩,hx,hy⟩
  simpa [Prod.smul_mk,Prod.mk_add_mk] using h

private theorem outer_hessian_relative_unscaled {b : ℝ} (hb : b < 1) :
    ∃ C ≥ 0, ∀ {c u v : ℝ}, c ∈ Icc 0 b → 0 ≤ u → u < v → v ≤ 1 →
      ∀ d, euclideanSquare d = 1 →
      |lineHessian (normalizeCost 0 0 1 c) (u,v) d -
        lineHessian (limitingCost 0 0 1) (u,v) d| ≤
      C*c * lineHessian (limitingCost 0 0 1) (u,v) d := by
  obtain ⟨M,hM,hConst⟩ := outer_coefficient_uniform hb
  refine ⟨6*M, by positivity, ?_⟩
  intro c u v hc hu huv hv₁ d hd
  have hv := hu.trans_lt huv
  have hg := sub_pos.mpr huv
  let p := fun t : ℝ => t • d + (u,v)
  let a := fun t : ℝ => normalizeCost 0 0 1 c (p t)
  let f := fun t : ℝ => limitingCost 0 0 1 (p t)
  let g := fun t : ℝ => outerCoefficient c (p t)
  let w := fun t : ℝ => 1 + c*g t
  have hp : Continuous p := by dsimp [p]; fun_prop
  have hpZero : p 0 = (u,v) := by simp [p]
  have hcu : c*u ≤ b := (mul_le_of_le_one_right hc.1 (huv.le.trans hv₁)).trans hc.2
  have hcv : c*v ≤ b := (mul_le_of_le_one_right hc.1 hv₁).trans hc.2
  have hW₀ : 2-c*v ≠ 0 := by linarith
  have hW₁ : 2-c*u-c*v ≠ 0 := by linarith
  have hD₀ : ContinuousAt (fun t : ℝ => 2-c*(p t).2) 0 := by fun_prop
  have hD₁ : ContinuousAt (fun t : ℝ => 2-c*(p t).1-c*(p t).2) 0 := by fun_prop
  have hW₀' := hD₀.eventually_ne (show 2-c*(p 0).2 ≠ 0 by simpa [p] using hW₀)
  have hW₁' := hD₁.eventually_ne (show 2-c*(p 0).1-c*(p 0).2 ≠ 0 by simpa [p] using hW₁)
  have hV' := hp.continuousAt.snd.eventually_ne (show (p 0).2 ≠ 0 by simpa [p] using hv.ne')
  have hGap' := (hp.continuousAt.snd.sub hp.continuousAt.fst).eventually_ne
    (show (p 0).2-(p 0).1 ≠ 0 by simpa [p] using hg.ne')
  have hEq : a =ᶠ[𝓝 0] w * f := by
    filter_upwards [hV', hGap', hW₀', hW₁'] with t hV hGap hW₀ hW₁
    exact outer_cap_factor hV hGap hW₀ hW₁
  have hf : ContDiffAt ℝ 2 f 0 := by
    have hf0 : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => 1/(z.2^2*(z.2-z.1))) (u,v) := by
      have hD : v^2*(v-u) ≠ 0 := by positivity
      fun_prop (disch := exact hD)
    have hp0 : ContDiffAt ℝ 2 p 0 := by dsimp [p]; fun_prop
    have hComp := (hpZero ▸ hf0).comp 0 hp0
    simpa [f,limitingCost,Function.comp_def] using hComp
  have hg' : ContDiffAt ℝ 2 g 0 := by
    have hg0 : ContDiffAt ℝ 2 (outerCoefficient c) (u,v) := by
      unfold outerCoefficient
      have hD : (2-c*v)*(2-c*u-c*v) ≠ 0 := mul_ne_zero hW₀ hW₁
      fun_prop (disch := exact hD)
    have hp0 : ContDiffAt ℝ 2 p 0 := by dsimp [p]; fun_prop
    have hComp := (hpZero ▸ hg0).comp 0 hp0
    exact hComp
  have hw : ContDiffAt ℝ 2 w 0 := contDiffAt_const.add (contDiffAt_const.mul hg')
  have ⟨h0,h1,h2⟩ := hConst hc ⟨hu,huv.le.trans hv₁⟩ ⟨hv.le,hv₁⟩ d hd
  have hw0 : |w 0-1| ≤ c*M := by
    dsimp [w]
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg hc.1]
    exact mul_le_mul_of_nonneg_left h0 hc.1
  have hDiff : DifferentiableAt ℝ g 0 := hg'.differentiableAt (by norm_num)
  have hw1 : |deriv w 0| ≤ c*M := by
    have h := (hDiff.hasDerivAt.const_mul c).const_add 1
    change HasDerivAt w (c*deriv g 0) 0 at h
    rw [h.deriv,abs_mul,abs_of_nonneg hc.1]
    exact mul_le_mul_of_nonneg_left h1 hc.1
  have hw2 : |iteratedDeriv 2 w 0| ≤ c*M := by
    have hcg : ContDiffAt ℝ 2 (fun t => c*g t) 0 := contDiffAt_const.mul hg'
    have hSum := iteratedDeriv_fun_add (contDiffAt_const (c := (1:ℝ))) hcg
    change iteratedDeriv 2 w 0 =
      iteratedDeriv 2 (fun _ : ℝ => (1:ℝ)) 0 + iteratedDeriv 2 (fun t => c*g t) 0 at hSum
    rw [hSum,iteratedDeriv_const_mul_field c g]
    simp only [iteratedDeriv_const, Nat.succ_ne_zero, ite_false, zero_add, abs_mul,
      abs_of_nonneg hc.1]
    exact mul_le_mul_of_nonneg_left h2 hc.1
  obtain ⟨hfPos,hfFirst,hfValue⟩ := outer_limit_hessian_controls_value hu huv hv₁ d hd
  have hRel := product_hessian_relative hf hw hfPos (mul_nonneg hc.1 hM) hfFirst hfValue hw0 hw1 hw2
  unfold lineHessian
  change |iteratedDeriv 2 a 0 - iteratedDeriv 2 f 0| ≤ 6*M*c*iteratedDeriv 2 f 0
  rw [hEq.iteratedDeriv_eq 2]
  convert hRel using 1
  ring

private theorem lineHessian_direction_scale (f : (ℝ × ℝ) → ℝ)
    (z d : ℝ × ℝ) (k : ℝ) :
    lineHessian f z (k • d) = k ^ 2 * lineHessian f z d := by
  let p := fun t : ℝ => f (t • d + z)
  have hEq : (fun t : ℝ => f (t • (k • d) + z)) = fun t => p (k*t) := by
    funext t
    rw [smul_smul, mul_comm t k]
  have hD : deriv (fun t : ℝ => p (k*t)) = fun t => k * deriv p (k*t) := by
    funext t
    simpa only [smul_eq_mul] using deriv_comp_mul_left k p t
  unfold lineHessian
  rw [hEq, iteratedDeriv_succ, iteratedDeriv_one, hD, deriv_const_mul_field]
  rw [show deriv (fun t : ℝ => deriv p (k*t)) 0 = k * deriv (deriv p) (k*0) by
    simpa only [smul_eq_mul] using deriv_comp_mul_left k (deriv p) 0]
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  change k * (k * deriv (deriv p) (k*0)) = k^2 * deriv (deriv p) 0
  rw [mul_zero]
  ring

private theorem normalize_outer_scale (c k : ℝ) (z : ℝ × ℝ) :
    normalizeCost 0 0 1 c (k • z) = (k^3)⁻¹ * normalizeCost 0 0 1 (c*k) z := by
  rcases z with ⟨u,v⟩
  simp only [normalizeCost, Prod.smul_mk, smul_eq_mul, zero_mul, one_mul, zero_add]
  have hcU : c*(k*u) = (c*k)*u := by ring
  have hcV : c*(k*v) = (c*k)*v := by ring
  rw [hcU,hcV, show k*v-k*u = k*(v-u) by ring, mul_pow]
  rw [show k^2 * v^2 * (2-c*k*v) * (k*(v-u)) * (2-c*k*u-c*k*v) =
    k^3 * (v^2 * (2-c*k*v) * (v-u) * (2-c*k*u-c*k*v)) by ring]
  rw [div_mul_eq_div_div_swap, div_eq_mul_inv (_ / _)]
  ring

private theorem normalized_outer_hessian_depth_scale (c : ℝ) {k : ℝ}
    (hk : 0 < k) (z d : ℝ × ℝ) :
    lineHessian (normalizeCost 0 0 1 c) (k • z) d =
      (k^5)⁻¹ * lineHessian (normalizeCost 0 0 1 (c*k)) z d := by
  let p := fun t : ℝ => t • (k⁻¹ • d) + z
  have hEq : (fun t : ℝ => normalizeCost 0 0 1 c (t • d + k • z)) =
      fun t => (k^3)⁻¹ * normalizeCost 0 0 1 (c*k) (p t) := by
    funext t
    have hPoint : k • p t = t • d + k • z := by
      dsimp [p]
      simp only [smul_add,smul_smul]
      rw [show k*(t*k⁻¹) = t by field_simp]
    rw [← hPoint, normalize_outer_scale c k]
  unfold lineHessian
  rw [hEq, iteratedDeriv_const_mul_field]
  change (k^3)⁻¹ * lineHessian (normalizeCost 0 0 1 (c*k)) z (k⁻¹ • d) = _
  rw [lineHessian_direction_scale]
  have hFactor : (k ^ 3)⁻¹ * (k⁻¹) ^ 2 = (k^5)⁻¹ := by
    field_simp
  rw [← mul_assoc,hFactor]
  rfl

private theorem outer_cost_zero : normalizeCost 0 0 1 0 = limitingCost 0 0 1 := by
  funext z
  rcases z with ⟨u,v⟩
  simp [normalizeCost, limitingCost, show v^2 * 2 * (v-u) * 2 = 4*(v^2*(v-u)) by ring,
    div_mul_eq_div_div_swap]
  norm_num [div_eq_mul_inv]
  ring

/-- The relative error is linear in the physical outer depth c*v. -/
theorem normalized_outer_hessian_relative :
    let readCost := fun input : ℝ × (ℝ × ℝ) =>
      normalizeCost 0 0 1 input.1 input.2
    ∀ {b : ℝ}, b < 1 →
      ∃ C ≥ 0, ∀ {c u v : ℝ}, c ∈ Icc 0 b → 0 ≤ u → u < v → v ≤ 1 →
        ∀ d : ℝ × ℝ,
        |lineHessian (fun x => readCost (c, x)) (u,v) d -
          lineHessian (limitingCost 0 0 1) (u,v) d| ≤
        C*(c*v) * lineHessian (limitingCost 0 0 1) (u,v) d := by
  intro readCost b hb
  obtain ⟨C,hC,hBound⟩ := outer_hessian_relative_unscaled hb
  refine ⟨C,hC,?_⟩
  intro c u v hc hu huv hv₁ d
  have hv := hu.trans_lt huv
  have hCap : c*v ∈ Icc 0 b := ⟨mul_nonneg hc.1 hv.le,
    (mul_le_of_le_one_right hc.1 hv₁).trans hc.2⟩
  let z : ℝ × ℝ := (u/v,1)
  have hz : v • z = (u,v) := by
    dsimp [z]
    simp [mul_div_cancel₀, hv.ne']
  have hRel (D : ℝ × ℝ) (hD : euclideanSquare D = 1) :
      |lineHessian (normalizeCost 0 0 1 c) (u,v) D -
        lineHessian (limitingCost 0 0 1) (u,v) D| ≤
        C*(c*v) * lineHessian (limitingCost 0 0 1) (u,v) D := by
    have hAt := hBound hCap (div_nonneg hu hv.le) ((div_lt_one hv).mpr huv) le_rfl D hD
    rw [← hz]
    simp only [← outer_cost_zero, normalized_outer_hessian_depth_scale c hv,
      normalized_outer_hessian_depth_scale 0 hv, zero_mul] at *
    rw [← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (v^5)⁻¹)]
    exact (mul_le_mul_of_nonneg_left hAt (by positivity)).trans_eq (by ring)
  change |lineHessian (normalizeCost 0 0 1 c) (u,v) d -
    lineHessian (limitingCost 0 0 1) (u,v) d| ≤ _
  by_cases hd : d = 0
  · subst d
    simpa only [zero_smul,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,sub_self,abs_zero]
      using (show |lineHessian (normalizeCost 0 0 1 c) (u,v) ((0:ℝ) • ((1,0):ℝ × ℝ)) -
        lineHessian (limitingCost 0 0 1) (u,v) ((0:ℝ) • ((1,0):ℝ × ℝ))| ≤
        C*(c*v) * lineHessian (limitingCost 0 0 1) (u,v) ((0:ℝ) • ((1,0):ℝ × ℝ)) by
        simp only [lineHessian_direction_scale,zero_pow (by decide : (2:ℕ) ≠ 0),
          zero_mul,sub_self,abs_zero,mul_zero,le_refl])
  let r := Real.sqrt (euclideanSquare d)
  have hPos : 0 < euclideanSquare d := by
    have hNonneg : 0 ≤ euclideanSquare d := by unfold euclideanSquare; positivity
    refine lt_of_le_of_ne hNonneg (Ne.symm ?_)
    intro h
    unfold euclideanSquare at h
    apply hd
    apply Prod.ext
    · change d.1 = 0
      nlinarith [sq_nonneg d.2]
    · change d.2 = 0
      nlinarith [sq_nonneg d.1]
  have hr : 0 < r := Real.sqrt_pos.2 hPos
  let D := r⁻¹ • d
  have hUnit : euclideanSquare D = 1 := by
    have hScale : euclideanSquare D = (r⁻¹)^2 * euclideanSquare d := by
      dsimp [D,euclideanSquare]
      ring
    rw [hScale, ← Real.sq_sqrt hPos.le]
    change (r⁻¹)^2 * r^2 = 1
    rw [← mul_pow, inv_mul_cancel₀ hr.ne', one_pow]
  have hEq : r • D = d := by simp [D,smul_smul,hr.ne']
  have hComparison := hRel D hUnit
  rw [← hEq, lineHessian_direction_scale (normalizeCost 0 0 1 c) (u,v) D r,
    lineHessian_direction_scale (limitingCost 0 0 1) (u,v) D r,
    ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg r)]
  exact (mul_le_mul_of_nonneg_left hComparison (sq_nonneg r)).trans_eq (by ring)

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.OuterHessianCapRelative
