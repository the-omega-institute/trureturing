/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterRootCubic
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterRootCubic
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Taylor, mathlib/module/Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno]
   utility: none
   digest: The positive cubic displacement makes the quadratic threshold cap strictly slack. -/

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterRootSecondOrder
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionInnerThreshold
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedMovingScalePenalty

/-! The exact stationarity quotient cancels the second derivative of the inner optimizer.
Its next coefficient controls the cap on the quadratic equality path. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Asymptotics Filter Set
open scoped Asymptotics ContDiff Topology

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterRootCubic

private theorem quadraticTaylor {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) :
    (fun δ => f δ - (f 0 + deriv f 0 * δ + iteratedDeriv 2 f 0 / 2 * δ ^ 2))
      =o[𝓝[>] (0 : ℝ)] (fun δ => δ ^ 2) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hf.eventually (by norm_num))
  have hzero : (0 : ℝ) ∈ Metric.ball 0 ε := Metric.mem_ball_self hε
  have hconv : Convex ℝ (Metric.ball (0 : ℝ) ε) := convex_ball _ _
  have huniq : UniqueDiffOn ℝ (Metric.ball (0 : ℝ) ε) := Metric.isOpen_ball.uniqueDiffOn
  have hsmooth : ContDiffOn ℝ 2 f (Metric.ball (0 : ℝ) ε) :=
    fun x hx => (show ContDiffAt ℝ 2 f x from hball hx).contDiffWithinAt
  have h := taylor_isLittleO (n := 2) hconv hzero hsmooth
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds 0 hε)] at h
  refine (h.mono nhdsWithin_le_nhds).congr' (.of_forall ?_) (.of_forall (fun δ => by simp))
  intro δ
  change f δ - taylorWithinEval f 2 (Metric.ball 0 ε) 0 δ =
    f δ - (f 0 + deriv f 0 * δ + iteratedDeriv 2 f 0 / 2 * δ ^ 2)
  congr 1
  rw [show (2 : ℕ) = 1 + 1 by decide, taylorWithinEval_succ f 1,
    taylorWithinEval_succ f 0, taylor_within_zero_eval,
    iteratedDerivWithin_eq_iteratedDeriv huniq hf hzero,
    iteratedDerivWithin_eq_iteratedDeriv huniq (hf.of_le (by norm_num)) hzero, iteratedDeriv_one]
  norm_num [smul_eq_mul]
  ring

private theorem cubicFromStationarity {q numer denom : ℝ → ℝ} {C E M B : ℝ}
    (hB : B ≠ 0)
    (hdenom : Tendsto denom (𝓝[>] (0 : ℝ)) (𝓝 B))
    (heq : ∀ᶠ δ in 𝓝[>] (0 : ℝ), q δ * denom δ = δ * numer δ)
    (hres : Tendsto (fun δ => (numer δ - (C + E * δ) * denom δ) / δ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 M)) :
    Tendsto (fun δ => (q δ - C * δ - E * δ ^ 2) / δ ^ 3)
      (𝓝[>] (0 : ℝ)) (𝓝 (M / B)) := by
  have hne := hdenom.eventually (IsOpen.mem_nhds isOpen_compl_singleton (show B ∈ {0}ᶜ from hB))
  apply (hres.div hdenom hB).congr'
  filter_upwards [heq, hne, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with δ hq hd hδ
  have hδne := (show 0 < δ from hδ).ne'
  have hdne : denom δ ≠ 0 := hd
  change (numer δ - (C + E * δ) * denom δ) / δ ^ 2 / denom δ =
    (q δ - C * δ - E * δ ^ 2) / δ ^ 3
  rw [div_div, div_eq_div_iff (mul_ne_zero (pow_ne_zero _ hδne) hdne) (pow_ne_zero _ hδne)]
  linear_combination -δ ^ 2 * hq

private abbrev rightZero := 𝓝[>] (0 : ℝ)

private def Quad (f : ℝ → ℝ) (a b c : ℝ) : Prop :=
  (fun δ => f δ - (a + b * δ + c * δ ^ 2)) =o[rightZero] (fun δ => δ ^ 2)

private theorem Quad.tendsto {f : ℝ → ℝ} {a b c : ℝ} (h : Quad f a b c) :
    Tendsto f rightZero (𝓝 a) := by
  have hδ : Tendsto (fun δ : ℝ => δ) rightZero (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hp : Tendsto (fun δ => a + b * δ + c * δ ^ 2) rightZero (𝓝 a) := by
    simpa using ((hδ.const_mul b).const_add a).add ((hδ.pow 2).const_mul c)
  have hr := h.tendsto_zero_of_tendsto (by simpa using hδ.pow 2)
  simpa only [zero_add, sub_add_cancel] using hr.add hp

private theorem Quad.add {f g : ℝ → ℝ} {a b c d e k : ℝ}
    (hf : Quad f a b c) (hg : Quad g d e k) :
    Quad (fun δ => f δ + g δ) (a+d) (b+e) (c+k) := by
  exact (IsLittleO.add hf hg).congr_left fun δ => by ring

private theorem Quad.mul {f g : ℝ → ℝ} {a b c d e k : ℝ}
    (hf : Quad f a b c) (hg : Quad g d e k) :
    Quad (fun δ => f δ * g δ) (a*d) (a*e+b*d) (a*k+b*e+c*d) := by
  let fp (δ : ℝ) := a + b*δ + c*δ^2
  let gp (δ : ℝ) := d + e*δ + k*δ^2
  have hδ : Tendsto (fun δ : ℝ => δ) rightZero (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hfp : Tendsto fp rightZero (𝓝 a) := by
    simpa [fp] using ((hδ.const_mul b).const_add a).add ((hδ.pow 2).const_mul c)
  have hfg : (fun δ => (f δ - fp δ) * g δ) =o[rightZero] (fun δ => δ ^ 2) := by
    simpa only [mul_one] using IsLittleO.mul_isBigO hf (isBigO_const_of_tendsto
      (Quad.tendsto hg) (show (1 : ℝ) ≠ 0 from one_ne_zero))
  have hpg : (fun δ => fp δ * (g δ - gp δ)) =o[rightZero] (fun δ => δ ^ 2) := by
    simpa only [one_mul] using (isBigO_const_of_tendsto hfp
      (show (1 : ℝ) ≠ 0 from one_ne_zero)).mul_isLittleO hg
  have higher : (fun δ : ℝ => (b*k+c*e)*δ^3 + c*k*δ^4)
      =o[rightZero] (fun δ => δ ^ 2) := by
    have hz : Tendsto (fun δ => (b*k+c*e)*δ + c*k*δ^2) rightZero (𝓝 0) := by
      simpa using (hδ.const_mul (b*k+c*e)).add ((hδ.pow 2).const_mul (c*k))
    have hh := ((isLittleO_one_iff ℝ).mpr hz).mul_isBigO (isBigO_refl (fun δ : ℝ => δ^2) rightZero)
    exact (by simpa only [one_mul] using hh : _ =o[rightZero] (fun δ => δ^2)).congr_left
      (fun δ => by ring)
  exact ((hfg.add hpg).add higher).congr_left fun δ => by dsimp [fp, gp]; ring

private theorem Quad.normalized {f : ℝ → ℝ} {a b c : ℝ} (h : Quad f a b c) :
    Tendsto (fun δ => (f δ - a - b*δ) / δ^2) rightZero (𝓝 c) := by
  have hz := (IsLittleO.tendsto_div_nhds_zero h).add (tendsto_const_nhds (x := c))
  rw [zero_add] at hz
  apply hz.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with δ hδ
  have hn : δ ≠ 0 := (show 0 < δ from hδ).ne'
  field_simp
  ring

private theorem Quad.poly (a b c : ℝ) :
    Quad (fun δ => a+b*δ+c*δ^2) a b c := by
  simp [Quad]

private theorem Quad.congr {f g : ℝ → ℝ} {a b c a' b' c' : ℝ} (hf : Quad f a b c)
    (hfg : f =ᶠ[rightZero] g) (h₀ : a = a') (h₁ : b = b') (h₂ : c = c') :
    Quad g a' b' c' := by
  subst a'; subst b'; subst c'
  exact IsLittleO.congr' hf (hfg.fun_sub (.refl _ _)) (.refl _ _)

private theorem Quad.inv {f : ℝ → ℝ} {a b c : ℝ} (hf : Quad f a b c) (ha : a ≠ 0) :
    Quad (fun δ => (f δ)⁻¹) a⁻¹ (-(b / a^2)) (b^2 / a^3 - c / a^2) := by
  let B := -(b / a^2)
  let C := b^2 / a^3 - c / a^2
  let p (δ : ℝ) := a⁻¹ + B*δ + C*δ^2
  have hp : Quad p a⁻¹ B C := Quad.poly _ _ _
  have hprod := Quad.mul hf hp
  have hres : (fun δ => f δ * p δ - 1) =o[rightZero] (fun δ => δ^2) := by
    have h₁ : a * B + b * a⁻¹ = 0 := by
      dsimp [B]; field_simp; ring
    have h₂ : a * C + b * B + c * a⁻¹ = 0 := by
      dsimp [B, C]; field_simp; ring
    simpa only [Quad, mul_inv_cancel₀ ha, h₁, h₂, zero_mul, add_zero] using hprod
  have hinv := (Quad.tendsto hf).inv₀ ha
  have hbounded : (fun δ => (f δ)⁻¹) =O[rightZero] (fun _ => (1 : ℝ)) :=
    isBigO_const_of_tendsto hinv one_ne_zero
  have hne : ∀ᶠ δ in rightZero, f δ ≠ 0 :=
    (Quad.tendsto hf).eventually (IsOpen.mem_nhds isOpen_compl_singleton
      (show a ∈ {0}ᶜ from ha))
  have h := (hres.const_mul_left (-1)).mul_isBigO hbounded
  simp only [mul_one] at h
  apply h.congr' _ (.refl _ _)
  filter_upwards [hne] with δ hδ
  change -1 * (f δ * p δ - 1) * (f δ)⁻¹ = (f δ)⁻¹ - p δ
  field_simp
  ring

private theorem Quad.const (a : ℝ) : Quad (fun _ => a) a 0 0 :=
  (Quad.poly a 0 0).congr (Eventually.of_forall fun _ => by simp) rfl rfl rfl

private theorem Quad.sub {f g : ℝ → ℝ} {a b c d e k : ℝ}
    (hf : Quad f a b c) (hg : Quad g d e k) :
    Quad (fun δ => f δ - g δ) (a-d) (b-e) (c-k) := by
  exact (IsLittleO.sub hf hg).congr_left fun δ => by ring

private theorem Quad.constMul {f : ℝ → ℝ} {a b c : ℝ}
    (hf : Quad f a b c) (k : ℝ) : Quad (fun δ => k * f δ) (k*a) (k*b) (k*c) := by
  exact (IsLittleO.const_mul_left hf k).congr_left fun δ => by ring

private theorem Quad.square {f : ℝ → ℝ} {a b c : ℝ} (hf : Quad f a b c) :
    Quad (fun δ => f δ ^ 2) (a ^ 2) (2*a*b) (2*a*c+b^2) :=
  (hf.mul hf).congr (Eventually.of_forall fun _ => by ring) (by ring) (by ring) (by ring)

private theorem vInverse {q : ℝ → ℝ} {C E : ℝ} (hq : Quad q 0 C E) :
    Quad (fun δ => (1 - q δ ^ 2)⁻¹) 1 0 (C^2) := by
  have hv : Quad (fun δ => 1-q δ^2) 1 0 (-(C^2)) := by
    have hh := (Quad.const 1).sub hq.square
    convert hh using 1 <;> ring
  convert hv.inv one_ne_zero using 1 <;> ring

private theorem weightedNumerJet {X q : ℝ → ℝ} {x a b C E : ℝ}
    (hx : Quad X x a b) (hq : Quad q 0 C E) :
    Quad (fun δ => (1 + q δ) * (1 + 3 * q δ) * (1 - X δ - q δ ^ 2) /
      (2 * (1 - q δ ^ 2) ^ 3) + q δ * (1 + q δ) / ((1 - q δ ^ 2) ^ 2))
      ((1-x)/2) ((2*(1-x)+1)*C-a/2)
      ((2*(1-x)+1)*E+(3*(1-x)+1/2)*C^2-2*C*a-b/2) := by
  have hv := vInverse hq
  have hv2 : Quad (fun δ => (1-q δ^2)⁻¹ ^ 2) 1 0 (2*C^2) := by
    convert hv.square using 1 <;> ring
  have hv3 : Quad (fun δ => (1-q δ^2)⁻¹ ^ 3) 1 0 (3*C^2) := by
    refine (hv2.mul hv).congr (Eventually.of_forall ?_) (by ring) (by ring) (by ring)
    intro; ring
  have h1 := (Quad.const 1).add hq
  have h3 := (Quad.const 1).add (hq.constMul 3)
  have hG := ((Quad.const 1).sub hx).sub hq.square
  have hfirst := (((h1.mul h3).mul hG).mul hv3).constMul (1/2)
  have hsecond := (hq.mul h1).mul hv2
  refine (hfirst.add hsecond).congr (Eventually.of_forall ?_) (by ring) (by ring) (by ring)
  intro δ
  simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
  ring

private theorem weightedDenomJet {X q A : ℝ → ℝ} {x a b C E A₀ A₁ A₂ α : ℝ}
    (hx : Quad X x a b) (hq : Quad q 0 C E) (hA : Quad A A₀ A₁ A₂) :
    Quad (fun δ => α * (1 - X δ - q δ ^ 2) / (2 * (1 - q δ ^ 2) ^ 2) +
      2 * (A δ + α / (4 * (1 - q δ ^ 2))))
      (α*(1-x)/2 + 2*A₀+α/2) (-(α*a)/2 + 2*A₁)
      (α*((2*(1-x)-1)*C^2-b)/2+2*A₂+α*C^2/2) := by
  have hv := vInverse hq
  have hv2 : Quad (fun δ => (1-q δ^2)⁻¹ ^ 2) 1 0 (2*C^2) := by
    convert hv.square using 1 <;> ring
  have hG := ((Quad.const 1).sub hx).sub hq.square
  have hfirst := (hG.mul hv2).constMul (α/2)
  have hsecond := (hA.add (hv.constMul (α/4))).constMul 2
  refine (hfirst.add hsecond).congr (Eventually.of_forall ?_) (by ring) (by ring) (by ring)
  intro δ
  simp only [div_eq_mul_inv, mul_inv_rev, inv_pow]
  ring

private theorem baselineDeriv2 {A : ℝ → ℝ} {x α : ℝ} (hx : x < 1)
    (hA : ContDiffAt ℝ 2 A x) (hstat : (1 - x) * deriv A x = -(A x + α / 4)) :
    HasDerivAt (deriv (fun y => 6 * (A y + α / 4) / (1 - y) + α / 2))
      (6 * iteratedDeriv 2 A x / (1 - x)) x := by
  have hs := (sub_pos.mpr hx).ne'
  have hnear : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ A y :=
    (hA.eventually (by norm_num)).mono fun _ h => (show ContDiffAt ℝ 2 A _ from h).differentiableAt (by norm_num)
  have hd : deriv (fun y => 6 * (A y + α / 4) / (1 - y) + α / 2) =ᶠ[𝓝 x]
      fun y => 6 * (deriv A y / (1 - y) + (A y + α / 4) / (1 - y)^2) := by
    filter_upwards [hnear, Iio_mem_nhds hx] with y hAy hy
    have hys := (sub_pos.mpr (show y < 1 from hy)).ne'
    have hyD : HasDerivAt (fun v : ℝ => 1 - v) (-1) y := (hasDerivAt_id y).const_sub 1
    rw [(((((hAy.hasDerivAt.add_const (α / 4)).const_mul 6).fun_div hyD hys)).add_const
      (α / 2)).deriv]
    field_simp [hys]
    ring
  have hD : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
  have hA' := (hA.differentiableAt (by norm_num)).hasDerivAt
  have hA'' : HasDerivAt (deriv A) (iteratedDeriv 2 A x) x := by
    rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one]
    exact ((hA.derivWithin (m := 1) (by norm_num)).differentiableAt_one).hasDerivAt
  have hsum := ((hA''.fun_div hD hs).fun_add
    ((hA'.add_const (α / 4)).fun_div (hD.fun_pow 2) (pow_ne_zero 2 hs))).const_mul 6
  apply (show HasDerivAt _ (6 * iteratedDeriv 2 A x / (1 - x)) x from ?_).congr_of_eventuallyEq hd
  convert hsum using 1
  field_simp [hs]
  linear_combination -8 * (1 - x) * hstat

private theorem Quad.comp {A X : ℝ → ℝ} {x a b : ℝ}
    (hA : ContDiffAt ℝ 2 A x) (hX : ContDiffAt ℝ 2 X 0)
    (hx : X 0 = x) (ha : deriv X 0 = a) (hb : iteratedDeriv 2 X 0 / 2 = b) :
    Quad (A ∘ X) (A x) (deriv A x * a)
      (deriv A x * b + iteratedDeriv 2 A x / 2 * a^2) := by
  have hm : ContDiffAt ℝ 2 A (X 0) := hx.symm ▸ hA
  have hf := hm.comp 0 hX
  have h₁ : deriv (A ∘ X) 0 = deriv A x * a := by
    rw [deriv_comp 0 (hm.differentiableAt (by norm_num)) (hX.differentiableAt (by norm_num)),
      hx, ha]
  have h₂ : iteratedDeriv 2 (A ∘ X) 0 / 2 = deriv A x * b + iteratedDeriv 2 A x / 2 * a^2 := by
    rw [iteratedDeriv_comp_two hm hX, hx, ha, ← hb]
    ring
  simpa only [Quad, Function.comp_apply, hx, h₁, h₂] using quadraticTaylor hf

private theorem weightedCubicResidual {A X q : ℝ → ℝ} {x a b C E α D s : ℝ}
    (hs : s ≠ 0) (hD : D ≠ 0) (hsx : s = 1-x)
    (hbase : D = 4 * A x + α * (1+s))
    (ha : iteratedDeriv 2 A x * a = 1 / (2*s))
    (hAstat : s * deriv A x = -(A x + α/4))
    (hC : C = s / D) (hE : E = 2*s*(2*s+1)/D^2)
    (hA : Quad (A ∘ X) (A x) (deriv A x * a)
      (deriv A x * b + iteratedDeriv 2 A x / 2 * a^2))
    (hX : Quad X x a b) (hq : Quad q 0 C E) :
    let numer := fun δ => (1 + q δ) * (1 + 3 * q δ) * (1 - X δ - q δ^2) /
      (2 * (1 - q δ^2)^3) + q δ * (1 + q δ) / (1 - q δ^2)^2
    let denom := fun δ => α * (1 - X δ - q δ^2) / (2 * (1 - q δ^2)^2) +
      2 * (A (X δ) + α / (4 * (1 - q δ^2)))
    Quad denom (D/2) (-(D/(2*s))*a) (α*s*C^2-(D/(2*s))*b+iteratedDeriv 2 A x*a^2) ∧
    Quad (fun δ => numer δ - (C+E*δ)*denom δ) 0 0
      ((2*s+1)*E+(3*s+1/2-α*s*C)*C^2+a*C/(2*s)) := by
  dsimp only
  have hdA : deriv A x = α/4 - D/(4*s) := by
    rw [hbase]
    field_simp [hs]
    linear_combination 4 * hAstat
  have hd : Quad (fun δ => α * (1 - X δ - q δ^2) / (2 * (1 - q δ^2)^2) +
      2 * (A (X δ) + α / (4 * (1 - q δ^2)))) (D/2) (-(D/(2*s))*a)
      (α*s*C^2-(D/(2*s))*b+iteratedDeriv 2 A x*a^2) :=
    (weightedDenomJet hX hq hA (α := α)).congr (Filter.Eventually.of_forall fun _ => rfl)
      (by rw [hbase, hsx]; ring)
      (by rw [hdA]; field_simp; ring)
      (by rw [hdA, ← hsx]; field_simp; ring)
  refine ⟨hd, ?_⟩
  have hn := weightedNumerJet hX hq
  have hlin : Quad (fun δ => C + E * δ) C E 0 := by simpa using Quad.poly C E 0
  refine (hn.sub (hlin.mul hd)).congr (Filter.Eventually.of_forall fun _ => rfl) ?_ ?_ ?_
  · rw [← hsx, hC]
    field_simp
    ring
  · rw [← hsx, hC, hE]
    field_simp
    ring
  · rw [← hsx, hC, hE]
    field_simp at ha ⊢
    linear_combination -a * D^2 * ha

open AnchoredSamplingUniqueness (legalRatios)
open AnchoredSamplingWeightedOuter (weightedCost weighted_outer_endpoint_criterion)
open WeightedTransitionAnalytic
  (innerEquation innerEquation_baseline inner_minimizer_stationary signedCost outerNumer
    outerDenom weighted_optimizer_root_analytic)
open WeightedTransitionInnerCurvature (inner_cost_first_order_at_threshold scaleOneInnerCost_analytic)
open WeightedTransitionInnerThreshold (weighted_inner_threshold_contDiff)
open WeightedMovingScalePenalty (optimal_root_with_cap reduced_cost_of_capped_minimum)
open WeightedTransitionOuterRegularity (analytic_root_hasDeriv)
open WeightedTransitionQuadratic
  (scaleOneInnerCost scaleOneInnerCost_pos weighted_optimal_right_parameters
    weighted_outer_quadratic_gap weighted_outer_root_stationary weightedCost_root_slice)

private theorem innerAcurvature {α β x : ℝ} (hα : 0 < α) (hβ : 0 < β) (hx : 0 < x)
    (hx₁ : x < 1) (hstat : (1 - x) * deriv (scaleOneInnerCost α β) x =
      -(scaleOneInnerCost α β x + α / 4)) :
    deriv (deriv (fun y => weightedCost α β α 1 y 1)) x =
      6 * iteratedDeriv 2 (scaleOneInnerCost α β) x / (1-x) := by
  let A := scaleOneInnerCost α β
  have hA : ContDiffAt ℝ 2 A x :=
    (scaleOneInnerCost_analytic (α := α) (β := β) hx hx₁).of_le le_top
  let G := fun y => 6 * (A y + α / 4) / (1 - y) + α / 2
  have he : (fun y => signedCost α β (0, (y, 0))) =ᶠ[𝓝 x] G := by
    filter_upwards [Iio_mem_nhds hx₁] with y hy
    have hsy := (sub_pos.mpr (show y < 1 from hy)).ne'
    simp only [G, signedCost, A, zero_pow (by decide : 2 ≠ 0), sub_zero, one_pow, mul_one, zero_mul]
    field_simp [hsy]
    ring
  have hf : deriv (fun y => weightedCost α β α 1 y 1) =ᶠ[𝓝 x] deriv G := by
    filter_upwards [eventually_eventually_nhds.2 he, Ioo_mem_nhds hx hx₁] with y hy hy'
    exact (innerEquation_baseline hα hβ hy').symm.trans
      ((show (fun z => signedCost α β (0, (z, 0))) =ᶠ[𝓝 y] G from hy).deriv_eq)
  exact hf.deriv_eq.trans (baselineDeriv2 hx₁ hA hstat).deriv

/-- The cubic coefficient of the actual scale-one outer root is strictly positive. -/
theorem weighted_outer_root_cubic {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (opt : ℝ → ℝ × ℝ) (hopt : ∀ δ ≤ α, opt δ ∈ legalRatios ∧ IsMinOn
      (fun z : ℝ × ℝ => weightedCost α β (α - δ) 1 z.1 z.2) legalRatios (opt δ)) :
    let x := (opt 0).1
    let s := 1 - x
    let D := 4 * scaleOneInnerCost α β x + α * (2 - x)
    let C := s / D
    let E := 2 * s * (2 * s + 1) / D ^ 2
    let a := deriv (fun δ => (opt δ).1) 0
    let F := (2/D) * ((2*s+1)*E+(3*s+1/2-α*s*C)*C^2+a*C/(2*s))
    0 < F ∧ Tendsto (fun δ => (√(1 - (opt δ).2) - C*δ - E*δ^2) / δ^3) (𝓝[>] (0 : ℝ)) (𝓝 F) := by
  dsimp only
  let x := (opt 0).1
  let s := 1 - x
  let A := scaleOneInnerCost α β
  let D := 4 * A x + α * (2 - x)
  let C := s / D
  let E := 2 * s * (2*s+1) / D^2
  let a := deriv (fun δ => (opt δ).1) 0
  let M := (2*s+1)*E+(3*s+1/2-α*s*C)*C^2+a*C/(2*s)
  change 0 < (2/D)*M ∧ Tendsto _ _ (𝓝 ((2/D)*M))
  have hzero := hopt 0 hα.le
  have hx : x ∈ Ioo 0 1 := ⟨hzero.1.1, hzero.1.2.1.trans_le hzero.1.2.2⟩
  have hs : 0 < s := sub_pos.mpr hx.2
  have hApos := scaleOneInnerCost_pos hα.le hβ hx.1 hx.2
  have hDb : D = 4 * A x + α * (1+s) := by dsimp only [D, s]; ring
  have hD : α*(1+s) < D := by rw [hDb]; linarith only [hApos]
  have hDpos := (mul_pos hα (by positivity : 0 < 1+s)).trans hD
  have hbaseOuter : (opt 0).2 = 1 := by
    have he := hzero
    rw [sub_zero] at he
    exact (weighted_outer_endpoint_criterion hα.le hβ hα.le).2.1.mpr le_rfl
      1 ⟨zero_lt_one, le_rfl⟩ (opt 0) he
  have hinner := inner_minimizer_stationary hα hβ hα.le hzero.1 hzero.2
  change innerEquation α β (0, (x, √(1 - (opt 0).2))) = 0 at hinner
  rw [hbaseOuter, sub_self, Real.sqrt_zero] at hinner
  have hAstat : s * deriv A x = -(A x + α/4) := by
    have hstat := inner_cost_first_order_at_threshold (α := α) (β := β) hx.1 hx.2 hinner
    change (1-x) * deriv A x = _ at hstat
    linarith
  have hoptR : ∀ δ ∈ Icc (0 : ℝ) α, opt δ ∈ legalRatios ∧ IsMinOn
      (fun z : ℝ × ℝ => weightedCost α β (α - δ) 1 z.1 z.2) legalRatios (opt δ) :=
    fun δ hδ => hopt δ hδ.2
  obtain ⟨_, hClim, _⟩ := weighted_outer_quadratic_gap hα hβ opt hoptR
  obtain ⟨_, hElim⟩ := WeightedOuterRootSecondOrder.weighted_outer_root_second_order hα hβ opt hoptR
  obtain ⟨P, hP, hP₀, hPright⟩ := weighted_optimizer_root_analytic hα hβ opt hoptR
  let X := fun δ => (P δ).1
  let Q := fun δ => (P δ).2
  let b := iteratedDeriv 2 X 0 / 2
  have hX : ContDiffAt ℝ 2 X 0 := (contDiffAt_fst.comp 0 hP.contDiffAt).of_le le_top
  have hQ : ContDiffAt ℝ 2 Q 0 := (contDiffAt_snd.comp 0 hP.contDiffAt).of_le le_top
  have hX₀ : X 0 = x := by simpa only using congrArg Prod.fst hP₀
  have hQ₀ : Q 0 = 0 := congrArg Prod.snd hP₀
  have hXright : X =ᶠ[rightZero] fun δ => (opt δ).1 :=
    hPright.mono (fun _ h => by simpa only using congrArg Prod.fst h)
  have hQright : Q =ᶠ[rightZero] fun δ => √(1 - (opt δ).2) :=
    hPright.mono (fun _ h => congrArg Prod.snd h)
  have hQC : HasDerivAt Q C 0 :=
    analytic_root_hasDeriv (hQ.differentiableAt (by norm_num)) hQ₀ hQright hClim
  have hQTaylor : Quad Q 0 C (iteratedDeriv 2 Q 0 / 2) := by
    simpa only [Quad, hQ₀, hQC.deriv] using quadraticTaylor hQ
  have hQE : iteratedDeriv 2 Q 0 / 2 = E := by
    apply tendsto_nhds_unique (f := fun δ => (√(1 - (opt δ).2) - C*δ) / δ^2) ?_ hElim
    apply hQTaylor.normalized.congr'
    filter_upwards [hQright] with δ he
    rw [he, sub_zero]
  rw [hQE] at hQTaylor
  obtain ⟨_, hSlope, ha⟩ := weighted_inner_threshold_contDiff hα hβ opt hopt
  change 0 < a at ha
  have hX₁ : deriv X 0 = a := by
    have hDa : HasDerivAt (fun δ => (opt δ).1) a 0 := hSlope.differentiableAt.hasDerivAt
    exact (uniqueDiffWithinAt_Ioi (0 : ℝ)).eq_deriv _
      (hX.differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt
      (hDa.hasDerivWithinAt.congr_of_eventuallyEq hXright hX₀)
  have hXTaylor : Quad X x a b := by
    simpa only [Quad, hX₀, hX₁, b] using quadraticTaylor hX
  have hA : ContDiffAt ℝ 2 A x :=
    (scaleOneInnerCost_analytic (α := α) (β := β) hx.1 hx.2).of_le le_top
  have hcurv := innerAcurvature hα hβ hx.1 hx.2 hAstat
  have haCurv : iteratedDeriv 2 A x * a = 1 / (2*s) := by
    have haSlope := hSlope.deriv
    change a = 3 / s^2 / deriv (deriv (fun y => weightedCost α β α 1 y 1)) x at haSlope
    rw [haSlope, hcurv]
    have hn : iteratedDeriv 2 A x ≠ 0 := by
      intro hz
      change iteratedDeriv 2 A x = 0 at hz
      rw [show iteratedDeriv 2 (scaleOneInnerCost α β) x = 0 from hz, mul_zero, zero_div] at hcurv
      rw [hcurv, div_zero] at haSlope
      exact ha.ne' haSlope
    change iteratedDeriv 2 (scaleOneInnerCost α β) x ≠ 0 at hn
    field_simp
    ring
  obtain ⟨hDen, hRes⟩ := weightedCubicResidual hs.ne' hDpos.ne' (rfl : s = 1-x)
    hDb haCurv hAstat (rfl : C = s/D) (rfl : E = _) (Quad.comp hA hX hX₀ hX₁ rfl) hXTaylor hQTaylor
  let den := fun δ => outerDenom α β (X δ) (Q δ)
  let num := fun δ => outerNumer (X δ) (Q δ)
  change Quad den _ _ _ at hDen
  have hnumeq : (fun δ =>
      (1 + Q δ) * (1 + 3 * Q δ) * (1 - X δ - Q δ^2) / (2*(1 - Q δ^2)^3) +
        Q δ * (1 + Q δ) / (1 - Q δ^2)^2) = num := by
    funext δ
    dsimp only [num, outerNumer]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  rw [hnumeq] at hRes
  change Quad (fun δ => num δ - (C+E*δ)*den δ) 0 0 M at hRes
  have hstat : ∀ᶠ δ in rightZero, Q δ * den δ = δ * num δ := by
    filter_upwards [hXright, hQright, weighted_optimal_right_parameters hα] with δ hx' hq' hδ
    have ho := hopt δ hδ.2
    simpa only [den, num, hx', hq', outerDenom, outerNumer] using weighted_outer_root_stationary hα.le hβ hδ ho.1 ho.2
  have hLim := cubicFromStationarity (div_ne_zero hDpos.ne' (by norm_num)) hDen.tendsto hstat
    (by simpa only [sub_zero, zero_mul] using hRes.normalized :
      Tendsto (fun δ => (num δ - (C + E*δ)*den δ)/δ^2) rightZero (𝓝 M))
  have hCpos : 0 < C := div_pos hs hDpos
  have hEpos : 0 < E := by dsimp only [E]; positivity
  have hbound : α*s*C < s := by
    dsimp only [C]
    rw [← mul_div_assoc, div_lt_iff₀ hDpos]
    have hlt : α*s < D := by nlinarith only [hα, hD]
    nlinarith only [mul_lt_mul_of_pos_right hlt hs]
  have hmid : 0 < 3*s+1/2-α*s*C := by linarith
  refine ⟨by dsimp only [M]; positivity, ?_⟩
  rw [show (2/D)*M = M/(D/2) by field_simp]
  exact hLim.congr' (hQright.mono fun δ hq => by rw [hq])

/-- The quadratic threshold path is strictly slack near the scale-one transition. -/
theorem weighted_quadratic_threshold_slack {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (opt : ℝ × ℝ → ℝ × ℝ)
    (hopt : ∀ p ∈ Ioc (0 : ℝ) 1 ×ˢ Iic α, opt p ∈ legalRatios ∧ IsMinOn
      (fun z : ℝ × ℝ => weightedCost α β (α - p.2) p.1 z.1 z.2) legalRatios (opt p)) :
    let x := (opt (1, 0)).1
    let s := 1 - x
    let D := 4 * scaleOneInnerCost α β x + α * (2 - x)
    let C := s / D
    let E := 2 * s * (2 * s + 1) / D^2
    let r := fun δ => C*δ + E*δ^2
    let t := fun δ => 1 - (r δ)^2
    let m := fun p : ℝ × ℝ => weightedCost α β (α-p.2) p.1 (opt p).1 (opt p).2
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), t δ ∈ Ioc 0 1 ∧ (opt (1, δ)).2 < t δ ∧
      t δ * (opt (t δ, δ)).2 = (opt (1, δ)).2 ∧
      m (t δ, δ) / (t δ)^3 = m (1, δ) := by
  dsimp only
  let x := (opt (1, 0)).1
  let s := 1 - x
  let D := 4 * scaleOneInnerCost α β x + α * (2 - x)
  let C := s/D
  let E := 2*s*(2*s+1)/D^2
  let r := fun δ : ℝ => C*δ+E*δ^2
  let t := fun δ : ℝ => 1-(r δ)^2
  let q := fun δ : ℝ => √(1 - (opt (1, δ)).2)
  have hunit (δ : ℝ) (hd : δ ≤ α) := hopt (1, δ) ⟨⟨zero_lt_one, le_rfl⟩, hd⟩
  have hunitR : ∀ δ ∈ Icc (0 : ℝ) α, (opt (1, δ)) ∈ legalRatios ∧ IsMinOn
      (fun z : ℝ × ℝ => weightedCost α β (α - δ) 1 z.1 z.2) legalRatios (opt (1, δ)) :=
    fun δ hd => hunit δ hd.2
  have hC : 0 < C := (weighted_outer_quadratic_gap hα hβ (fun δ => opt (1, δ)) hunitR).1
  have hE : 0 < E :=
    (WeightedOuterRootSecondOrder.weighted_outer_root_second_order hα hβ
      (fun δ => opt (1, δ)) hunitR).1
  obtain ⟨hF, hlim⟩ := weighted_outer_root_cubic hα hβ (fun δ => opt (1, δ)) hunit
  have habove := hlim.eventually (Ioi_mem_nhds hF)
  have hr₀ : Tendsto r rightZero (𝓝 0) := by
    have hd : Tendsto (fun δ : ℝ => δ) rightZero (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [r, mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] using
      (hd.const_mul C).add ((hd.pow 2).const_mul E)
  have hrlt := hr₀.eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [habove, hrlt, weighted_optimal_right_parameters hα] with δ ha hrl hδ
  have hrpos : 0 < r δ := by
    have hp := hδ.1
    dsimp only [r]
    positivity
  have he : r δ < q δ := by
    change 0 < (q δ - C*δ - E*δ^2) / δ^3 at ha
    have hd := (div_pos_iff_of_pos_right (pow_pos hδ.1 3)).1 ha
    dsimp only [r]
    linarith only [hd]
  have ht : t δ ∈ Ioc 0 1 :=
    ⟨by change 0 < 1 - (r δ)^2; nlinarith only [hrpos, show r δ < 1 from hrl],
      sub_le_self _ (sq_nonneg _)⟩
  have hu := hunit δ hδ.2
  have hv₁ : (opt (1, δ)).2 ≤ 1 := hu.1.2.2
  have hq₂ : q δ ^ 2 = 1 - (opt (1, δ)).2 := Real.sq_sqrt (sub_nonneg.mpr hv₁)
  have hv : (opt (1, δ)).2 < t δ := by
    dsimp only [t]
    nlinarith only [hq₂, sq_lt_sq' (show -(q δ) < r δ by
      linarith only [hrpos, Real.sqrt_nonneg (1 - (opt (1, δ)).2)]) he]
  have hm := hopt (t δ, δ) ⟨ht, hδ.2⟩
  have hcap := optimal_root_with_cap hα.le hβ (sub_nonneg.mpr hδ.2) ht hu hm
  have hroot : √(1 - t δ) = r δ := by
    change √(1 - (1 - (r δ)^2)) = r δ
    rw [sub_sub_cancel, Real.sqrt_sq_eq_abs, abs_of_pos hrpos]
  rw [hroot, max_eq_right he.le] at hcap
  have hv2 : t δ * (opt (t δ, δ)).2 = (opt (1, δ)).2 := by
    have hv_le : t δ * (opt (t δ, δ)).2 ≤ 1 :=
      (mul_le_of_le_one_right ht.1.le hm.1.2.2).trans ht.2
    have hsquare := Real.sq_sqrt (sub_nonneg.mpr hv_le)
    rw [hcap, hq₂] at hsquare
    linarith only [hsquare]
  have hinner := inner_minimizer_stationary hα hβ hδ.2 hu.1 hu.2
  have hx : (opt (1, δ)).1 ∈ Ioo 0 (1 - (q δ)^2) := by
    rw [hq₂, sub_sub_cancel]
    exact ⟨hu.1.1, hu.1.2.1⟩
  have hcost := reduced_cost_of_capped_minimum hα.le hβ hδ.2 ht hm.1 hm.2 hcap.symm hx hinner
  have hunitCost := weightedCost_root_slice hα.le hβ.le hδ.2 hx.1 (Real.sqrt_nonneg _) hx.2
  change weightedCost α β (α - δ) 1 (opt (1, δ)).1 (1 - q δ ^ 2) =
    signedCost α β (δ, ((opt (1, δ)).1, q δ)) at hunitCost
  rw [show 1 - q δ ^ 2 = (opt (1, δ)).2 by rw [hq₂, sub_sub_cancel]] at hunitCost
  exact ⟨ht, hv, hv2, hcost.trans hunitCost.symm⟩

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterRootCubic
