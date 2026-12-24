/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionInnerCurvature
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedTransitionInnerCurvature
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno]
   utility: none
   digest: The actual inner-depth slope has a positive jump in its one-sided derivatives. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionOuterRegularity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# One-sided curvature of the optimal inner depth

Factoring the signed-cost difference isolates the quadratic correction to the
inner stationarity equation at the active endpoint.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set
open scoped ContDiff Topology
noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionInnerCurvature

open WeightedTransitionAnalytic (Param innerEquation signedCost)
open WeightedTransitionQuadratic (scaleOneInnerCost)
open AnchoredSamplingStability (triplePositiveFactor)

section
variable (α δ A x q : ℝ)

private def rootSlice : ℝ :=
  (8 - 2 * x) * ((A + α / (4 * (1 - q ^ 2)) -
      δ * ((1 + q) / (2 * (1 - q ^ 2) ^ 2))) / (1 - x - q ^ 2)) - 2 * A

private def squareCoefficient : ℝ :=
  (8 - 2 * x) * ((A + α / 4) / ((1 - x) * (1 - x - q ^ 2)) +
    α / (4 * (1 - q ^ 2) * (1 - x - q ^ 2)) -
    δ * (((1 - x) * (2 - q ^ 2) + (1 - q ^ 2) ^ 2) /
      (2 * (1 - q ^ 2) ^ 2 * (1 - x) * (1 - x - q ^ 2))))

private def linearCoefficient : ℝ :=
  (8 - 2 * x) / (2 * (1 - q ^ 2) ^ 2 * (1 - x - q ^ 2))

theorem signed_cost_factor (hs : 1 - x ≠ 0) (hv : 1 - q ^ 2 ≠ 0) (hgap : 1 - x - q ^ 2 ≠ 0) :
    rootSlice α δ A x q - rootSlice α δ A x 0 =
      q ^ 2 * squareCoefficient α δ A x q - δ * q * linearCoefficient x q := by
  simp only [rootSlice, squareCoefficient, linearCoefficient,
    zero_pow (by decide : 2 ≠ 0),
    sub_zero, one_pow]
  field_simp [hs, hv, hgap]
  ring

end

def correctionU (α β : ℝ) (p : Param) : ℝ :=
  squareCoefficient α p.1 (scaleOneInnerCost α β p.2.1) p.2.1 p.2.2

def correctionV (p : Param) : ℝ :=
  linearCoefficient p.2.1 p.2.2

private def innerPartial (f : Param → ℝ) (p : Param) : ℝ :=
  deriv (fun z => f (p.1, (z, p.2.2))) p.2.1

private theorem innerPartial_analytic {f : Param → ℝ} {p : Param}
    (hf : ContDiffAt ℝ ω f p) :
    ContDiffAt ℝ ω (innerPartial f) p := by
  let g : Param → ℝ → ℝ := fun z x => f (z.1, (x, z.2.2))
  let pr : Param → ℝ := fun z => z.2.1
  let R : Param × ℝ → Param := fun z => (z.1.1, (z.2, z.1.2.2))
  have hc : ContDiffAt ℝ ω (Function.uncurry g) (p, pr p) := by
    change ContDiffAt ℝ ω (f ∘ R) (p, pr p)
    exact hf.comp (p, pr p)
      (show ContDiffAt ℝ ω R (p, pr p) by dsimp only [R]; fun_prop)
  exact (hc.fderiv (show ContDiffAt ℝ ω pr p by dsimp only [pr]; fun_prop) (by simp)).clm_apply
    (g := fun _ => (1 : ℝ)) contDiffAt_const

theorem scaleOneInnerCost_analytic {α β x : ℝ} (hx : 0 < x) (hx₁ : x < 1) :
    ContDiffAt ℝ ω (scaleOneInnerCost α β) x := by
  have hs : ContDiffAt ℝ ω (fun z : ℝ => Real.sqrt (1 - z)) x :=
    (Real.contDiffAt_sqrt (sub_pos.mpr hx₁).ne').comp x (by fun_prop)
  unfold scaleOneInnerCost triplePositiveFactor
  simp only [one_mul]
  fun_prop (disch := positivity)

theorem correction_analytic {α β : ℝ} {p : Param}
    (hx : 0 < p.2.1) (hx₁ : p.2.1 < 1) (hgap : p.2.1 < 1 - p.2.2 ^ 2) :
    ContDiffAt ℝ ω (correctionU α β) p ∧ ContDiffAt ℝ ω correctionV p := by
  have hv := (hx.trans hgap).ne'
  have hg : 1 - p.2.1 - p.2.2 ^ 2 ≠ 0 := by linarith
  have hs := (sub_pos.mpr hx₁).ne'
  have hA : ContDiffAt ℝ ω (fun z : Param => scaleOneInnerCost α β z.2.1) p := by
    change ContDiffAt ℝ ω (scaleOneInnerCost α β ∘ fun z : Param => z.2.1) p
    exact (scaleOneInnerCost_analytic (α := α) (β := β) hx hx₁).comp p
      (show ContDiffAt ℝ ω (fun z : Param => z.2.1) p by fun_prop)
  constructor
  · unfold correctionU squareCoefficient
    fun_prop (disch := first | exact hg | exact hv | exact hs | positivity)
  · unfold correctionV linearCoefficient
    fun_prop (disch := first | exact hg | exact hv | positivity)

private theorem stationarity_decomposition {α β δ x q : ℝ}
    (hx : 0 < x) (hx₁ : x < 1) (hgap : x < 1 - q ^ 2) :
    innerEquation α β (δ, (x, q)) - innerEquation α β (δ, (x, 0)) =
      q ^ 2 * innerPartial (correctionU α β) (δ, (x, q)) -
        δ * q * innerPartial correctionV (δ, (x, q)) := by
  let frozen (f : Param → ℝ) : ℝ → ℝ := fun z => f (δ, (z, q))
  let endpoint : ℝ → ℝ := fun z => signedCost α β (δ, (z, 0))
  have hctx : ContDiffAt ℝ ω (fun z : ℝ => (δ, (z, q))) x := by fun_prop
  have hctx₀ : ContDiffAt ℝ ω (fun z : ℝ => (δ, (z, (0 : ℝ)))) x := by fun_prop
  have hC := (WeightedTransitionAnalytic.signedCost_analytic (α := α) (β := β)
    (p := (δ, (x, q))) hx hx₁ hgap).comp x hctx
  have hE := (WeightedTransitionAnalytic.signedCost_analytic (α := α) (β := β)
    (p := (δ, (x, 0))) hx hx₁ (by simpa using hx₁)).comp x hctx₀
  obtain ⟨hU, hV⟩ := correction_analytic (α := α) (β := β) (p := (δ, (x, q))) hx hx₁ hgap
  have dh (f : ℝ → ℝ) (hf : ContDiffAt ℝ ω f x) :
      HasDerivAt f (deriv f x) x := (hf.differentiableAt (by simp)).hasDerivAt
  have hL := (dh (frozen (signedCost α β)) hC).fun_sub (dh endpoint hE)
  have hU' : ContDiffAt ℝ ω (frozen (correctionU α β)) x := by
    change ContDiffAt ℝ ω (correctionU α β ∘ fun z => (δ, (z, q))) x
    exact hU.comp x hctx
  have hV' : ContDiffAt ℝ ω (frozen correctionV) x := by
    change ContDiffAt ℝ ω (correctionV ∘ fun z => (δ, (z, q))) x
    exact hV.comp x hctx
  have hR := ((dh _ hU').const_mul (q ^ 2)).fun_sub ((dh _ hV').const_mul (δ * q))
  have he : (fun z => frozen (signedCost α β) z - endpoint z) =ᶠ[𝓝 x]
      fun z => q ^ 2 * frozen (correctionU α β) z - δ * q * frozen correctionV z := by
    filter_upwards [Iio_mem_nhds hx₁, Iio_mem_nhds hgap] with z hz hzq
    have hv := (hx.trans hgap).ne'
    have hlt : z < 1 - q ^ 2 := hzq
    have hg : 1 - z - q ^ 2 ≠ 0 := by linarith
    exact signed_cost_factor α δ (scaleOneInnerCost α β z) z q (sub_pos.mpr hz).ne' hv hg
  exact hL.deriv.symm.trans (he.deriv_eq.trans hR.deriv)

private theorem iteratedDeriv_two_at_origin {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0)
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0) :
    iteratedDeriv 2 (fun t => f t * g t) 0 = 2 * deriv f 0 * deriv g 0 := by
  rw [iteratedDeriv_fun_mul hf hg]
  norm_num [Finset.sum_range_succ, hf₀, hg₀]

private theorem iteratedDeriv_two_zero_weighted {f g w : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0)
    (hw : ContDiffAt ℝ 2 w 0) (hf₀ : f 0 = 0) (hg₀ : g 0 = 0) :
    iteratedDeriv 2 (fun t => f t * g t * w t) 0 =
      2 * deriv f 0 * deriv g 0 * w 0 := by
  have h₂ := iteratedDeriv_two_at_origin hf hg hf₀ hg₀
  have hf' := (hf.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiableAt_one.hasDerivAt
  have hg' := (hg.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiableAt_one.hasDerivAt
  have h₁ : deriv (fun t => f t * g t) 0 = 0 := by
    simpa [hf₀, hg₀] using (hf'.fun_mul hg').deriv
  rw [iteratedDeriv_fun_mul (hf.mul hg) hw]
  norm_num [Finset.sum_range_succ, hf₀, hg₀, h₁, h₂]

private theorem iteratedDeriv_two_jet_difference {F : ℝ × ℝ → ℝ} {X Y : ℝ → ℝ} {x : ℝ}
    (hF : ContDiffAt ℝ 2 F (0, x)) (hX : ContDiffAt ℝ 2 X 0) (hY : ContDiffAt ℝ 2 Y 0)
    (hX₀ : X 0 = x) (hY₀ : Y 0 = x) (h₁ : deriv X 0 = deriv Y 0) :
    iteratedDeriv 2 (fun t => F (t, X t)) 0 -
      iteratedDeriv 2 (fun t => F (t, Y t)) 0 =
        fderiv ℝ F (0, x) (0, iteratedDeriv 2 X 0 - iteratedDeriv 2 Y 0) := by
  have hcX : ContDiffAt ℝ 2 (fun t => (t, X t)) 0 := contDiffAt_id.prodMk hX
  have hcY : ContDiffAt ℝ 2 (fun t => (t, Y t)) 0 := contDiffAt_id.prodMk hY
  have hFX : ContDiffAt ℝ 2 F ((fun t => (t, X t)) 0) := by simpa [hX₀] using hF
  have hFY : ContDiffAt ℝ 2 F ((fun t => (t, Y t)) 0) := by simpa [hY₀] using hF
  change iteratedDeriv 2 (F ∘ (fun t => (t, X t))) 0 -
    iteratedDeriv 2 (F ∘ (fun t => (t, Y t))) 0 = _
  have curveDeriv {Z : ℝ → ℝ} {t : ℝ} (hZ : DifferentiableAt ℝ Z t) :
      deriv (fun u => (u, Z u)) t = (1, deriv Z t) :=
    ((hasDerivAt_id t).prodMk hZ.hasDerivAt).deriv
  have curveSecond {Z : ℝ → ℝ} (hZ : ContDiffAt ℝ 2 Z 0) :
      iteratedDeriv 2 (fun u => (u, Z u)) 0 = (0, iteratedDeriv 2 Z 0) := by
    have he : deriv (fun u => (u, Z u)) =ᶠ[𝓝 (0 : ℝ)] fun u => (1, deriv Z u) := by
      filter_upwards [(hZ.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by simp)] with t ht
      exact curveDeriv ht.differentiableAt_one
    have hd : DifferentiableAt ℝ (deriv Z) 0 :=
      (hZ.derivWithin (m := 1) (by norm_num)).differentiableAt_one
    simp only [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_zero]
    rw [he.deriv_eq]
    exact ((hasDerivAt_const 0 (1 : ℝ)).prodMk hd.hasDerivAt).deriv
  rw [iteratedDeriv_vcomp_two (f := fun t => (t, X t)) hFX hcX,
    iteratedDeriv_vcomp_two (f := fun t => (t, Y t)) hFY hcY]
  rw [curveDeriv ((hX.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiableAt_one),
    curveDeriv ((hY.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).differentiableAt_one),
    curveSecond hX, curveSecond hY]
  simp only [hX₀, hY₀, h₁, add_sub_add_left_eq_sub]
  rw [← map_sub]
  congr 1
  ext <;> simp

private theorem two_jet_difference_of_stationarity
    {G : ℝ × ℝ → ℝ} {X Y Q U V : ℝ → ℝ} {x H C : ℝ}
    (hG : ContDiffAt ℝ 2 G (0, x))
    (hGX : HasDerivAt (fun z => G (0, z)) H x)
    (hX : ContDiffAt ℝ 2 X 0) (hY : ContDiffAt ℝ 2 Y 0)
    (hQ : ContDiffAt ℝ 2 Q 0) (hU : ContDiffAt ℝ 2 U 0) (hV : ContDiffAt ℝ 2 V 0)
    (hX₀ : X 0 = x) (hY₀ : Y 0 = x) (hQ₀ : Q 0 = 0)
    (hXY : deriv X 0 = deriv Y 0) (hQ₁ : deriv Q 0 = C)
    (hLeft : (fun t => G (t, Y t)) =ᶠ[𝓝 0] (fun _ => 0))
    (hRight : (fun t => G (t, X t)) =ᶠ[𝓝 0]
      fun t => t * Q t * V t - Q t * Q t * U t) :
    H * (iteratedDeriv 2 X 0 - iteratedDeriv 2 Y 0) = 2 * C * V 0 - 2 * C ^ 2 * U 0 := by
  have hL := iteratedDeriv_two_jet_difference hG hX hY hX₀ hY₀ hXY
  have hAxis : (fderiv ℝ G (0, x)) (0, 1) = H := by
    have hd := hG.differentiableAt (by norm_num)
    have he := (hd.hasFDerivAt.comp_hasDerivAt x (hasFDerivAt_prodMk_right 0 x).hasDerivAt)
    exact he.deriv.symm.trans hGX.deriv
  have hMap (z : ℝ) : (fderiv ℝ G (0, x)) (0, z) = H * z := by
    rw [show ((0, z) : ℝ × ℝ) = z • ((0, 1) : ℝ × ℝ) by simp, map_smul, hAxis,
      smul_eq_mul, mul_comm]
  have hL₂ : iteratedDeriv 2 (fun t => G (t, Y t)) 0 = 0 := by
    simpa [iteratedDeriv_const] using hLeft.iteratedDeriv_eq 2
  have hid : ContDiffAt ℝ 2 (fun t : ℝ => t) 0 := contDiffAt_id
  have hR₂ : iteratedDeriv 2 (fun t => G (t, X t)) 0 = 2 * C * V 0 - 2 * C ^ 2 * U 0 := by
    rw [hRight.iteratedDeriv_eq 2]
    rw [show (fun t => t * Q t * V t - Q t * Q t * U t) =
      (fun t => t * Q t * V t) - (fun t => Q t * Q t * U t) from rfl]
    rw [iteratedDeriv_sub ((hid.mul hQ).mul hV) ((hQ.mul hQ).mul hU)]
    rw [iteratedDeriv_two_zero_weighted hid hQ hV rfl hQ₀,
      iteratedDeriv_two_zero_weighted hQ hQ hU hQ₀ hQ₀, hQ₁, deriv_id'']
    ring
  linarith only [hL.trans (hMap _), hL₂, hR₂]


private theorem reduced_coefficient_derivatives {α x a : ℝ} {A : ℝ → ℝ}
    (hx : x < 1) (hA : HasDerivAt A a x)
    (hstat : (1 - x) * a = -A x - α / 4) :
    let D := fun y => 4 * A y + α * (2 - y)
    HasDerivAt (fun y => (8 - 2 * y) * D y / (4 * (1 - y) ^ 2))
      (3 * D x / (2 * (1 - x) ^ 3)) x ∧
    HasDerivAt (fun y => (8 - 2 * y) / (2 * (1 - y))) (3 / (1 - x) ^ 2) x := by
  let D := fun y => 4 * A y + α * (2 - y)
  have hs := (sub_pos.mpr hx).ne'
  have hD : HasDerivAt D (-(D x) / (1 - x)) x := by
    have hp : HasDerivAt (fun y => 2 - y) (-1) x := (hasDerivAt_id x).const_sub 2
    have hd := (hA.const_mul 4).fun_add (hp.const_mul α)
    convert hd using 1
    field_simp [hs]
    dsimp [D]
    linear_combination -4 * hstat
  have hB : HasDerivAt (fun y => 8 - 2 * y) (-2) x := by
    simpa using ((hasDerivAt_id x).const_mul 2).const_sub 8
  have hg : HasDerivAt (fun y => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
  have hsq : 4 * (1 - x) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hs)
  have hd : 2 * (1 - x) ≠ 0 := mul_ne_zero (by norm_num) hs
  constructor
  · convert (hB.fun_mul hD).fun_div ((hg.fun_pow 2).const_mul 4) hsq using 1
    norm_num
    field_simp [hs]
    ring
  · convert hB.fun_div (hg.const_mul 2) hd using 1
    norm_num
    field_simp [hs]
    ring

/-- The inner first-order condition at the weighted threshold. -/
theorem inner_cost_first_order_at_threshold {α β x : ℝ} (hx : 0 < x) (hx₁ : x < 1)
    (hstat : innerEquation α β (0, (x, 0)) = 0) :
    (1 - x) * deriv (scaleOneInnerCost α β) x = -scaleOneInnerCost α β x - α / 4 := by
  let A := scaleOneInnerCost α β
  let a := deriv A x
  have hdA : HasDerivAt A a x :=
    ((scaleOneInnerCost_analytic (α := α) (β := β) hx hx₁).differentiableAt (by simp)).hasDerivAt
  have hbase : (fun y => signedCost α β (0, (y, 0))) =ᶠ[𝓝 x]
      fun y => 6 * (A y + α / 4) / (1 - y) + α / 2 := by
    filter_upwards [Iio_mem_nhds hx₁] with y hy
    have hs := (sub_pos.mpr (show y < 1 from hy)).ne'
    simp only [signedCost, zero_pow (by decide : 2 ≠ 0), sub_zero, one_pow, mul_one, zero_mul, A]
    field_simp [hs]
    ring
  have hden : HasDerivAt (fun y => 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
  have he := ((((hdA.add_const (α / 4)).const_mul 6).fun_div hden
    (sub_pos.mpr hx₁).ne').add_const (α / 2))
  unfold innerEquation at hstat
  rw [hbase.deriv_eq, he.deriv] at hstat
  have hs := (sub_pos.mpr hx₁).ne'
  field_simp [hs] at hstat
  exact by linarith only [hstat]

private theorem correction_base {α β x : ℝ} (hx : 0 < x) (hx₁ : x < 1)
    (hstat : innerEquation α β (0, (x, 0)) = 0) :
    let D := 4 * scaleOneInnerCost α β x + α * (2 - x)
    innerPartial (correctionU α β) (0, (x, 0)) = 3 * D / (2 * (1 - x) ^ 3) ∧
    innerPartial correctionV (0, (x, 0)) = 3 / (1 - x) ^ 2 := by
  let A := scaleOneInnerCost α β
  let D := fun y => 4 * A y + α * (2 - y)
  let a := deriv A x
  have hdA : HasDerivAt A a x :=
    ((scaleOneInnerCost_analytic (α := α) (β := β) hx hx₁).differentiableAt (by simp)).hasDerivAt
  have hAstat : (1 - x) * a = -A x - α / 4 :=
    inner_cost_first_order_at_threshold hx hx₁ hstat
  obtain ⟨hU, hV⟩ := reduced_coefficient_derivatives hx₁ hdA hAstat
  have hUeq : (fun y => correctionU α β (0, (y, 0))) =ᶠ[𝓝 x]
      fun y => (8 - 2 * y) * D y / (4 * (1 - y) ^ 2) := by
    filter_upwards [Iio_mem_nhds hx₁] with y hy
    have hs := (sub_pos.mpr (show y < 1 from hy)).ne'
    simp only [correctionU, squareCoefficient, zero_pow (by decide : 2 ≠ 0), sub_zero, one_pow,
      mul_one, zero_mul, D, A]
    field_simp [hs]
    ring
  unfold innerPartial
  refine ⟨hUeq.deriv_eq.trans hU.deriv, ?_⟩
  convert hV.deriv using 1
  congr
  ext y
  simp [correctionV, linearCoefficient]

private theorem inner_curvature_jump_of_paths {α β : ℝ} {X Y Q : ℝ → ℝ} {x H C : ℝ}
    (hx : 0 < x) (hx₁ : x < 1)
    (hBase : innerEquation α β (0, (x, 0)) = 0)
    (hAxis : HasDerivAt (fun y => innerEquation α β (0, (y, 0))) H x)
    (hX : ContDiffAt ℝ ω X 0) (hY : ContDiffAt ℝ ω Y 0) (hQ : ContDiffAt ℝ ω Q 0)
    (hX₀ : X 0 = x) (hY₀ : Y 0 = x) (hQ₀ : Q 0 = 0)
    (hXY : deriv X 0 = deriv Y 0)
    (hC : C = (1 - x) / (4 * scaleOneInnerCost α β x + α * (2 - x)))
    (hCpos : 0 < C) (hQ₁ : deriv Q 0 = C)
    (hLeft : ∀ᶠ t in 𝓝 (0 : ℝ), innerEquation α β (t, (Y t, 0)) = 0)
    (hRight : ∀ᶠ t in 𝓝[>] (0 : ℝ), innerEquation α β (t, (X t, Q t)) = 0) :
    H * (iteratedDeriv 2 X 0 - iteratedDeriv 2 Y 0) =
      3 * C / (1 - x) ^ 2 := by
  let G : ℝ × ℝ → ℝ := fun p => innerEquation α β (p.1, (p.2, 0))
  let θ : ℝ → Param := fun t => (t, (X t, Q t))
  let U : ℝ → ℝ := innerPartial (correctionU α β) ∘ θ
  let V : ℝ → ℝ := innerPartial correctionV ∘ θ
  have hθ : ContDiffAt ℝ ω θ 0 := contDiffAt_id.prodMk (hX.prodMk hQ)
  have hθ₀ : θ 0 = (0, (x, 0)) := by simp [θ, hX₀, hQ₀]
  have hG₀ : ContDiffAt ℝ ω G (0, x) := by
    change ContDiffAt ℝ ω (innerEquation α β ∘ fun p : ℝ × ℝ => (p.1, (p.2, 0))) (0, x)
    apply (WeightedTransitionAnalytic.innerEquation_analytic (p := (0, (x, 0))) hx hx₁
      (by simpa using hx₁)).comp (0, x)
    fun_prop
  have hθI : ContDiffAt ℝ ω (innerEquation α β) (θ 0) := by
    rw [hθ₀]
    exact WeightedTransitionAnalytic.innerEquation_analytic hx hx₁ (by simpa using hx₁)
  have hFull : ∀ᶠ t in 𝓝 (0 : ℝ), innerEquation α β (θ t) = 0 := by
    have hne : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) :=
      nhdsWithin_mono 0 (fun _ ht => ne_of_gt ht)
    exact (hθI.comp 0 hθ).analyticAt.frequently_zero_iff_eventually_zero.mp
      (hRight.frequently.filter_mono hne)
  obtain ⟨hCU, hCV⟩ := correction_analytic (α := α) (β := β) (p := θ 0)
    (by simpa only [hθ₀] using hx) (by simpa only [hθ₀] using hx₁)
    (by simpa [hθ₀] using hx₁)
  have hU : ContDiffAt ℝ ω U 0 := (innerPartial_analytic hCU).comp 0 hθ
  have hV : ContDiffAt ℝ ω V 0 := (innerPartial_analytic hCV).comp 0 hθ
  have hdecomp : (fun t => G (t, X t)) =ᶠ[𝓝 (0 : ℝ)]
      fun t => t * Q t * V t - Q t * Q t * U t := by
    have hXc := hX.continuousAt
    have hQc := hQ.continuousAt
    have hgap : ContinuousAt (fun t => 1 - Q t ^ 2 - X t) 0 := by fun_prop
    have hgap₀ : 0 < 1 - Q 0 ^ 2 - X 0 := by simpa [hQ₀, hX₀] using hx₁
    have hXnear : ∀ᶠ t in 𝓝 (0 : ℝ), X t ∈ Ioo (0 : ℝ) 1 :=
      hXc.eventually (by rw [hX₀]; exact Ioo_mem_nhds hx hx₁)
    filter_upwards [hXnear, hgap.eventually (Ioi_mem_nhds hgap₀),
      hFull] with t ht hgt hz
    have hgap' : X t < 1 - Q t ^ 2 := sub_pos.mp hgt
    have he := stationarity_decomposition (α := α) (β := β) (δ := t) (q := Q t) ht.1 ht.2 hgap'
    change innerEquation α β (θ t) - G (t, X t) =
      (Q t) ^ 2 * U t - t * Q t * V t at he
    rw [hz] at he
    rw [pow_two] at he
    linarith only [he]
  have h2 : (2 : ℕ∞ω) ≤ ω := le_top
  rw [two_jet_difference_of_stationarity (hG₀.of_le h2) hAxis
    (hX.of_le h2) (hY.of_le h2) (hQ.of_le h2) (hU.of_le h2) (hV.of_le h2)
    hX₀ hY₀ hQ₀ hXY hQ₁ hLeft hdecomp]
  let D := 4 * scaleOneInnerCost α β x + α * (2 - x)
  obtain ⟨hU₀, hV₀⟩ := correction_base hx hx₁ hBase
  have hu : U 0 = 3 * D / (2 * (1 - x) ^ 3) := by
    simpa only [U, Function.comp_apply, hθ₀, D] using hU₀
  have hv : V 0 = 3 / (1 - x) ^ 2 := by
    simpa only [V, Function.comp_apply, hθ₀] using hV₀
  have hc : C = (1 - x) / D := hC
  have hD : D ≠ 0 := by
    intro hz
    rw [hc, hz, div_zero] at hCpos
    exact lt_irrefl 0 hCpos
  rw [hu, hv, hc]
  field_simp [hD, (sub_pos.mpr hx₁).ne']
  ring

open AnchoredSamplingUniqueness (legalRatios)
open AnchoredSamplingWeightedOuter (weightedCost weighted_outer_endpoint_criterion)
open WeightedTransitionAnalytic
  (baselineCost_deriv2_pos innerEquation_baseline inner_minimizer_stationary
    weighted_optimizer_root_analytic)
open WeightedTransitionQuadratic (weighted_outer_quadratic_gap weighted_optimal_right_parameters)
open WeightedTransitionInnerThreshold
  (left_branch weighted_inner_threshold_contDiff eventually_local_eq_on_side)
open WeightedTransitionOuterRegularity (analytic_root_hasDeriv distinct_one_sided_derivatives)

/- At the weighted tolerance threshold, the one-sided derivatives of the actual optimal
inner-depth slope differ by the product of its slope and the outer-root slope. -/
private theorem globally_minimizing_inner_curvature {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (opt : ℝ → ℝ × ℝ) (hopt : ∀ δ ≤ α, opt δ ∈ legalRatios ∧
      IsMinOn (fun z : ℝ × ℝ => weightedCost α β (α - δ) 1 z.1 z.2) legalRatios (opt δ)) :
    let x := (opt 0).1
    let A := scaleOneInnerCost α β x
    let C := (1 - x) / (4 * A + α * (2 - x))
    let inner := fun δ => (opt δ).1
    ∃ L R : ℝ,
      HasDerivWithinAt (deriv inner) L (Iio 0) 0 ∧
      HasDerivWithinAt (deriv inner) R (Ioi 0) 0 ∧
      R - L = C * deriv inner 0 ∧ L < R ∧ ¬ DifferentiableAt ℝ (deriv inner) 0 := by
  dsimp only
  let x := (opt 0).1
  let inner : ℝ → ℝ := fun δ => (opt δ).1
  let A := scaleOneInnerCost α β x
  let C := (1 - x) / (4 * A + α * (2 - x))
  let H := deriv (deriv (fun y => weightedCost α β α 1 y 1)) x
  have hm := hopt 0 hα.le
  have hx : x ∈ Ioo (0 : ℝ) 1 := ⟨hm.1.1, hm.1.2.1.trans_le hm.1.2.2⟩
  have hH : 0 < H := baselineCost_deriv2_pos hα hβ hx
  have hAxis : HasDerivAt (fun y => innerEquation α β (0, (y, 0))) H x := by
    have he : (fun y => innerEquation α β (0, (y, 0))) =ᶠ[𝓝 x]
        deriv (fun y => weightedCost α β α 1 y 1) := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact innerEquation_baseline hα hβ hy
    exact (differentiableAt_of_deriv_ne_zero hH.ne').hasDerivAt.congr_of_eventuallyEq he
  have hv₀ : (opt 0).2 = 1 := by
    have h := hm
    rw [sub_zero] at h
    exact (weighted_outer_endpoint_criterion hα.le hβ hα.le).2.1.mpr le_rfl
      1 ⟨zero_lt_one, le_rfl⟩ (opt 0) h
  have hBase : innerEquation α β (0, (x, 0)) = 0 := by
    have hi := inner_minimizer_stationary hα hβ hα.le hm.1 hm.2
    simpa [x, hv₀] using hi
  have hf := fun δ (hδ : δ ∈ Icc (0 : ℝ) α) => hopt δ hδ.2
  obtain ⟨Y, hY₀, hY, hMatchY, hStatY⟩ := left_branch hα hβ opt hopt
  obtain ⟨P, hP, hP₀, hMatchR⟩ := weighted_optimizer_root_analytic hα hβ opt hf
  let X := fun δ : ℝ => (P δ).1
  let Q := fun δ : ℝ => (P δ).2
  have hX : ContDiffAt ℝ ω X 0 := contDiffAt_fst.comp 0 hP.contDiffAt
  have hQ : ContDiffAt ℝ ω Q 0 := contDiffAt_snd.comp 0 hP.contDiffAt
  have hX₀ : X 0 = x := by
    change (P 0).1 = x
    rw [hP₀]
  have hQ₀ : Q 0 = 0 := congrArg Prod.snd hP₀
  have hMatchX : inner =ᶠ[𝓝[>] (0 : ℝ)] X :=
    hMatchR.mono fun _ h => (congrArg Prod.fst h).symm
  have hMatchQ : Q =ᶠ[𝓝[>] (0 : ℝ)] fun t => √(1 - (opt t).2) :=
    hMatchR.mono fun _ h => congrArg Prod.snd h
  have hStatX : ∀ᶠ t in 𝓝[>] (0 : ℝ), innerEquation α β (t, (X t, Q t)) = 0 := by
    filter_upwards [hMatchR, weighted_optimal_right_parameters hα] with t he ht
    have ho := hopt t ht.2
    change innerEquation α β (t, P t) = 0
    rw [he]
    exact inner_minimizer_stationary hα hβ ht.2 ho.1 ho.2
  obtain ⟨hCpos, hQlim, _⟩ := weighted_outer_quadratic_gap hα hβ opt hf
  have hQderiv := analytic_root_hasDeriv (C := C) (hQ.differentiableAt (by simp))
    hQ₀ hMatchQ hQlim
  obtain ⟨_, hInner, hIpos⟩ := weighted_inner_threshold_contDiff hα hβ opt hopt
  have h₁ : (1 : ℕ∞ω) ≤ ω := le_top
  have h₂ : (2 : ℕ∞ω) ≤ ω := le_top
  have hX' := ((hX.of_le h₁).differentiableAt_one).hasDerivAt
  have hY' := ((hY.of_le h₁).differentiableAt_one).hasDerivAt
  have hXL := hX'.hasDerivWithinAt.congr_of_eventuallyEq hMatchX hX₀.symm
  have hYL := hY'.hasDerivWithinAt.congr_of_eventuallyEq hMatchY hY₀.symm
  have hXderiv : deriv X 0 = deriv inner 0 :=
    (hXL.derivWithin (uniqueDiffWithinAt_Ioi _)).symm.trans
      (hInner.differentiableAt.derivWithin (uniqueDiffWithinAt_Ioi _))
  have hYderiv : deriv Y 0 = deriv inner 0 :=
    (hYL.derivWithin (uniqueDiffWithinAt_Iio _)).symm.trans
      (hInner.differentiableAt.derivWithin (uniqueDiffWithinAt_Iio _))
  have hD2 := inner_curvature_jump_of_paths hx.1 hx.2 hBase hAxis hX hY hQ hX₀ hY₀ hQ₀
    (hXderiv.trans hYderiv.symm) (C := C) rfl hCpos hQderiv.deriv hStatY hStatX
  have hX'' : DifferentiableAt ℝ (deriv X) 0 :=
    ((hX.of_le h₂).derivWithin (m := 1) (by norm_num)).differentiableAt_one
  have hY'' : DifferentiableAt ℝ (deriv Y) 0 :=
    ((hY.of_le h₂).derivWithin (m := 1) (by norm_num)).differentiableAt_one
  let R := deriv (deriv X) 0
  let L := deriv (deriv Y) 0
  have hR : HasDerivWithinAt (deriv inner) R (Ioi 0) 0 :=
    hX''.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq
      ((eventually_local_eq_on_side isOpen_Ioi hMatchX).mono fun _ he => he.deriv_eq)
      hXderiv.symm
  have hL : HasDerivWithinAt (deriv inner) L (Iio 0) 0 :=
    hY''.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq
      ((eventually_local_eq_on_side isOpen_Iio hMatchY).mono fun _ he => he.deriv_eq)
      hYderiv.symm
  have hDiff : R - L = C * deriv inner 0 := by
    simp only [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_zero] at hD2
    change H * (R - L) = _ at hD2
    have hslope : deriv inner 0 = 3 / (1 - x) ^ 2 / H := hInner.deriv
    rw [hslope, ← mul_div_assoc]
    apply (eq_div_iff hH.ne').mpr
    calc
      (R - L) * H = 3 * C / (1 - x) ^ 2 := by rw [mul_comm]; exact hD2
      _ = C * (3 / (1 - x) ^ 2) := by ring
  have hLt : L < R := sub_pos.mp (hDiff ▸ mul_pos hCpos hIpos)
  exact ⟨L, R, hL, hR, hDiff, hLt, distinct_one_sided_derivatives hL hR hLt.ne⟩

/-- Near the weighted tolerance threshold, the one-sided derivatives of the optimal
inner-depth slope differ by the product of that slope and the outer-root slope. -/
theorem weighted_inner_depth_curvature_jump {α β ε : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hε : 0 < ε) (opt : ℝ → ℝ × ℝ) (hopt : ∀ δ ∈ Ioo (-ε) ε, opt δ ∈ legalRatios ∧
      IsMinOn (fun z : ℝ × ℝ => weightedCost α β (α - δ) 1 z.1 z.2) legalRatios (opt δ)) :
    let x := (opt 0).1
    let A := scaleOneInnerCost α β x
    let C := (1 - x) / (4 * A + α * (2 - x))
    let inner := fun δ => (opt δ).1
    ∃ L R : ℝ,
      HasDerivWithinAt (deriv inner) L (Iio 0) 0 ∧
      HasDerivWithinAt (deriv inner) R (Ioi 0) 0 ∧
      R - L = C * deriv inner 0 ∧ L < R ∧ ¬ DifferentiableAt ℝ (deriv inner) 0 := by
  classical
  let design (δ : ℝ) (z : ℝ × ℝ) : Prop :=
    z ∈ legalRatios ∧ IsMinOn (fun p : ℝ × ℝ =>
      weightedCost α β (α - δ) 1 p.1 p.2) legalRatios z
  have hExist (δ : ℝ) : ∃ z, design (min δ α) z := by
    exact (weighted_outer_endpoint_criterion hα.le hβ
      (sub_nonneg.mpr (min_le_right δ α))).1 1 ⟨zero_lt_one, le_rfl⟩
  choose fallback hFallback using hExist
  let extended := fun δ => if δ ∈ Ioo (-ε) ε then opt δ else fallback δ
  have hExtended (δ : ℝ) (hδ : δ ≤ α) : design δ (extended δ) := by
    by_cases h : δ ∈ Ioo (-ε) ε
    · rw [show extended δ = opt δ from ite_eq_left h]
      exact hopt δ h
    · rw [show extended δ = fallback δ from ite_eq_right h]
      have chosen := hFallback δ
      rwa [min_eq_left hδ] at chosen
  have hnear : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_neg_of_pos hε) hε
  have h₀ : extended 0 = opt 0 := ite_eq_left ⟨neg_neg_of_pos hε, hε⟩
  let inner := fun δ => (opt δ).1
  let extInner := fun δ => (extended δ).1
  have hEq : deriv inner =ᶠ[𝓝 (0 : ℝ)] deriv extInner := by
    filter_upwards [hnear] with δ hδ
    have he : inner =ᶠ[𝓝 δ] extInner := by
      filter_upwards [isOpen_Ioo.mem_nhds hδ] with t ht
      change (opt t).1 = (extended t).1
      rw [show extended t = opt t from ite_eq_left ht]
    exact he.deriv_eq
  obtain ⟨L, R, hL, hR, hJump, hLt, hN⟩ :=
    globally_minimizing_inner_curvature hα hβ extended hExtended
  refine ⟨L, R, ?_, ?_, ?_, hLt, ?_⟩
  · exact hL.congr_of_eventuallyEq (hEq.filter_mono nhdsWithin_le_nhds) hEq.eq_of_nhds
  · exact hR.congr_of_eventuallyEq (hEq.filter_mono nhdsWithin_le_nhds) hEq.eq_of_nhds
  · have hDerivZero : deriv (fun δ => (opt δ).1) 0 =
        deriv (fun δ => (extended δ).1) 0 := hEq.eq_of_nhds
    simpa only [h₀, ← hDerivZero] using hJump
  · exact fun hd => hN (hd.congr_of_eventuallyEq hEq.symm)

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedTransitionInnerCurvature
