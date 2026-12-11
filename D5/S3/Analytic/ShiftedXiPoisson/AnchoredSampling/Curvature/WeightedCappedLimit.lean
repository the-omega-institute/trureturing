/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedCappedLimit
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedCappedLimit
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas]
   utility: none
   digest: The optimal capped curvature has a positive limiting coefficient attained on the cap edge. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedCappedCurvature
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open Set Filter Topology

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit

private def normalizeCost (α β γ c : ℝ) (z : ℝ × ℝ) : ℝ :=
  let u := z.1
  let v := z.2
  let p := 1 - c * u
  let q := 1 - c * v
  let s := 2 - c * u - c * v
  α * ((q ^ 2 + 3) / (2 * u ^ 2 * v * s) +
    (p ^ 2 + p * q + q ^ 2 - p - q + 3) / (2 * u * v ^ 2 * s)) +
  β * ((q ^ 2 + 3) / (u ^ 2 * (2 - c * u) * (v - u) * s)) +
  γ * ((p ^ 2 + 3) / (v ^ 2 * (2 - c * v) * (v - u) * s))

private theorem normalizeCost_eq {α β γ c u v : ℝ}
    (hc : c ∈ Ioc 0 1) (hu : 0 < u) (huv : u < v) (hv : v ≤ 1) :
    c ^ 3 * transformedCost α β γ (c * u, c * v) = normalizeCost α β γ c (u, v) := by
  have hvPos := hu.trans huv
  have hcu : c * u < 1 :=
    (mul_lt_mul_of_pos_left huv hc.1).trans_le ((mul_le_of_le_one_right hc.1.le hv).trans hc.2)
  have hcv := mul_le_of_le_one_right hc.1.le hv
  have hgap : c * v - c * u ≠ 0 := sub_ne_zero.mpr (mul_lt_mul_of_pos_left huv hc.1).ne'
  have hs : 2 - c * u - c * v ≠ 0 := by linarith [hcv.trans hc.2]
  have hu2 : 2 - c * u ≠ 0 := by linarith
  have hv2 : 2 - c * v ≠ 0 := by linarith [hcv.trans hc.2]
  simp only [transformedCost, normalizeCost]
  field_simp [hc.1.ne']

private theorem normalizeCost_zero {α β γ u v : ℝ} (hu : 0 < u) (huv : u < v) :
    normalizeCost α β γ 0 (u, v) =
      α * (1 / (u ^ 2 * v) + 1 / (u * v ^ 2)) +
      β / (u ^ 2 * (v - u)) + γ / (v ^ 2 * (v - u)) := by
  have hv := hu.trans huv
  have hgap := sub_pos.mpr huv
  simp only [normalizeCost, zero_mul, sub_zero]
  field_simp
  ring

private def normalizedInner (β c : ℝ) (z : ℝ × ℝ) : ℝ :=
  β * (((1 - c * z.2) ^ 2 + 3) /
    (z.1 ^ 2 * (2 - c * z.1) * (z.2 - z.1) * (2 - c * z.1 - c * z.2)))

private theorem normalizedInner_pointwise_floor {β c u v : ℝ}
    (hβ : 0 ≤ β) (hc : c ∈ Icc 0 1) (hu : 0 < u) (huv : u < v) (hv : v ≤ 1) :
    3 * β / (4 * u ^ 2 * (v - u)) ≤ normalizedInner β c (u, v) := by
  have hgap := sub_pos.mpr huv
  have hcu₀ := mul_nonneg hc.1 hu.le
  have hcv₀ := mul_nonneg hc.1 (hu.trans huv).le
  have hcu := (mul_le_of_le_one_left hu.le hc.2).trans_lt (huv.trans_le hv)
  have hcv := (mul_le_of_le_one_left (hu.trans huv).le hc.2).trans hv
  have hleft : 0 < 2 - c * u := by linarith
  have hright : 0 < 2 - c * u - c * v := by linarith
  have hDen : u ^ 2 * (2 - c * u) * (v - u) * (2 - c * u - c * v) ≤
      4 * u ^ 2 * (v - u) := by
    calc
      _ ≤ u ^ 2 * 2 * (v - u) * 2 := by
        have hleft' : 2 - c * u ≤ 2 := by linarith
        have hright' : 2 - c * u - c * v ≤ 2 := by linarith
        gcongr
      _ = _ := by ring
  have hnum : 0 ≤ (1 - c * v) ^ 2 + 3 := by positivity
  rw [mul_comm 3 β, mul_div_assoc]
  unfold normalizedInner
  exact mul_le_mul_of_nonneg_left
    (div_le_div₀ (by positivity) (by linarith [sq_nonneg (1 - c * v)]) (by positivity) hDen) hβ

private theorem compactInf_continuousWithin_zero {X : Type*} [PseudoMetricSpace X]
    {s : Set X} (hs : IsCompact s) (hne : s.Nonempty) {δ : ℝ} (hδ : 0 ≤ δ)
    {f : ℝ × X → ℝ} (hf : ContinuousOn f (Icc 0 δ ×ˢ s)) :
    Tendsto (fun c => sInf ((fun x => f (c, x)) '' s)) (𝓝[Icc 0 δ] 0)
      (𝓝 (sInf ((fun x => f (0, x)) '' s))) := by
  have hSlice {c : ℝ} (hc : c ∈ Icc 0 δ) : ContinuousOn (fun x => f (c, x)) s :=
    hf.comp (Continuous.prodMk_right c).continuousOn (fun x hx => ⟨hc, hx⟩)
  have hZero : (0 : ℝ) ∈ Icc 0 δ := ⟨le_rfl, hδ⟩
  obtain ⟨x₀, hx₀, hVal₀, hMin₀⟩ := hs.exists_sInf_image_eq_and_le hne (hSlice hZero)
  have hUniform := (isCompact_Icc.prod hs).uniformContinuousOn_of_continuous hf
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨t, ht, hDist⟩ := Metric.uniformContinuousOn_iff.mp hUniform ε hε
  refine ⟨t, ht, ?_⟩
  intro c hc hcNear
  obtain ⟨x, hx, hVal, hMin⟩ := hs.exists_sInf_image_eq_and_le hne (hSlice hc)
  have hClose {y : X} (hy : y ∈ s) : |f (c,y) - f (0,y)| < ε := by
    have h := hDist (c,y) ⟨hc,hy⟩ (0,y) ⟨hZero,hy⟩
      (by simpa only [dist_prod_same_right] using hcNear)
    simpa only [Real.dist_eq] using h
  rw [hVal, hVal₀, Real.dist_eq, abs_lt]
  exact ⟨by linarith [(abs_lt.mp (hClose hx)).1, hMin₀ x hx],
    by linarith [(abs_lt.mp (hClose hx₀)).2, hMin x₀ hx₀]⟩

private theorem convex_second_derivative_nonneg {s : Set ℝ} (hs : IsOpen s)
    {f : ℝ → ℝ} (hc : ConvexOn ℝ s f) (hd : ∀ x ∈ s, DifferentiableAt ℝ f x)
    {x : ℝ} (hx : x ∈ s) : 0 ≤ deriv (deriv f) x := by
  have hm := hc.monotoneOn_deriv hd
  rw [← derivWithin_of_isOpen hs hx]
  exact hm.derivWithin_nonneg

private theorem directionalHessian_continuousAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : (ℝ × E) → ℝ} {p : (ℝ × E) × E}
    (hf : ContDiffAt ℝ 2 f p.1) :
    ContinuousAt (fun q : (ℝ × E) × E =>
      iteratedFDeriv ℝ 2 f q.1 (fun _ => (0, q.2))) p := by
  have hderiv := hf.continuousAt_iteratedFDeriv (k := 2) le_rfl
  have hderiv' : ContinuousAt (fun q : (ℝ × E) × E => iteratedFDeriv ℝ 2 f q.1) p :=
    hderiv.comp_of_eq continuous_fst.continuousAt rfl
  have hdir : ContinuousAt (fun q : (ℝ × E) × E => fun _ : Fin 2 => ((0 : ℝ), q.2)) p := by
    fun_prop
  exact hderiv'.eval hdir

private theorem line_second_eq_second_frechet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : IsOpen s) {f : E → ℝ} (hf : ContDiffOn ℝ 2 f s)
    {p : E} (hp : p ∈ s) (d : E) :
    iteratedDeriv 2 (fun r : ℝ => f (r • d + p)) 0 =
      iteratedFDeriv ℝ 2 f p (fun _ => d) := by
  let g : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight d
  let translated := fun z : E => f (z + p)
  let domain := (fun z : E => z + p) ⁻¹' s
  have hDomain : IsOpen domain := hs.preimage (by fun_prop)
  have hPreimage : IsOpen (g ⁻¹' domain) := hDomain.preimage g.continuous
  have hZero : g 0 ∈ domain := by simpa [g, domain] using hp
  have hTranslated : ContDiffOn ℝ 2 translated domain :=
    hf.comp (by fun_prop) (fun z hz => hz)
  have hEq := g.iteratedFDerivWithin_comp_right hTranslated
    hDomain.uniqueDiffOn hPreimage.uniqueDiffOn hZero (i := 2) le_rfl
  rw [iteratedFDerivWithin_of_isOpen _ hPreimage hZero,
    iteratedFDerivWithin_of_isOpen _ hDomain hZero] at hEq
  have hLine : translated ∘ g = (fun r : ℝ => f (r • d + p)) := by
    funext r
    simp [translated, g]
  rw [hLine] at hEq
  rw [iteratedDeriv_eq_iteratedFDeriv, hEq]
  change (iteratedFDeriv ℝ 2 (fun z => f (z + p)) (g 0)) (fun _ => g 1) = _
  simp [iteratedFDeriv_comp_add_right, g]

private theorem convexOn_of_directional_second_nonneg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {u s : Set E}
    (hu : IsOpen u) (hsub : s ⊆ u) (hs : Convex ℝ s)
    {f : E → ℝ} (hf : ContDiffOn ℝ 2 f u)
    (h : ∀ z ∈ s, ∀ d : E, 0 ≤ iteratedFDeriv ℝ 2 f z (fun _ => d)) :
    ConvexOn ℝ s f := by
  refine ⟨hs, ?_⟩
  intro x hx y hy a b ha hb hab
  let d := y - x
  let line := fun r : ℝ => r • d + x
  let φ := fun r => f (line r)
  have hLineEq (r : ℝ) : line r = (1 - r) • x + r • y := by
    dsimp [line, d]
    rw [smul_sub, sub_smul, one_smul]
    abel
  have hLine (r : ℝ) (hr : r ∈ Icc 0 1) : line r ∈ s := by
    rw [hLineEq]
    exact hs hx hy (sub_nonneg.mpr hr.2) hr.1 (sub_add_cancel 1 r)
  have hSmooth : ContDiffOn ℝ 2 φ (line ⁻¹' u) :=
    hf.comp (by dsimp [line]; fun_prop) (fun _ hr => hr)
  have hOpen : IsOpen (line ⁻¹' u) := hu.preimage (by dsimp [line]; fun_prop)
  have hSlice (r : ℝ) (hr : r ∈ Icc 0 1) : ContDiffAt ℝ 2 φ r :=
    (hSmooth r (hsub (hLine r hr))).contDiffAt (hOpen.mem_nhds (hsub (hLine r hr)))
  have hderiv₁ : DifferentiableOn ℝ φ (Icc 0 1) :=
    fun r hr => ((hSlice r hr).differentiableAt (by norm_num)).differentiableWithinAt
  have hderiv₂ : DifferentiableOn ℝ (deriv φ) (Icc 0 1) := by
    intro r hr
    exact (((hSlice r hr).derivWithin (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).differentiableWithinAt
  have hNonneg (r : ℝ) (hr : r ∈ Icc 0 1) : 0 ≤ (deriv^[2] φ) r := by
    have ht := line_second_eq_second_frechet hu hf (hsub (hLine r hr)) d
    have hShift : (fun t : ℝ => f (t • d + line r)) = fun t => φ (t + r) := by
      funext t
      dsimp [φ, line]
      rw [add_smul, add_assoc]
    rw [hShift, iteratedDeriv_comp_add_const] at ht
    have hSecond : iteratedDeriv 2 φ r = iteratedFDeriv ℝ 2 f (line r) (fun _ => d) := by
      simpa only [zero_add] using ht
    have hNonneg := h (line r) (hLine r hr) d
    rw [← hSecond] at hNonneg
    simpa only [iteratedDeriv_eq_iterate] using hNonneg
  have hΦ := convexOn_of_deriv2_nonneg' (convex_Icc (0 : ℝ) 1) hderiv₁ hderiv₂ hNonneg
  have hj := hΦ.2 (show (0 : ℝ) ∈ Icc 0 1 by norm_num) (show (1 : ℝ) ∈ Icc 0 1 by norm_num) ha hb hab
  have hA : 1 - b = a := by linarith
  simpa [φ, line, d, hLineEq, hA, smul_eq_mul] using hj

private def euclideanSquare (z : ℝ × ℝ) : ℝ := z.1 ^ 2 + z.2 ^ 2

def lineHessian (f : (ℝ × ℝ) → ℝ) (z d : ℝ × ℝ) : ℝ :=
  iteratedDeriv 2 (fun r : ℝ => f (r • d + z)) 0

private theorem lineHessian_nonneg_of_convexOn {s : Set (ℝ × ℝ)} (hs : IsOpen s)
    {f : (ℝ × ℝ) → ℝ} (hf : ConvexOn ℝ s f) (hSmooth : ContDiffOn ℝ 2 f s)
    {z : ℝ × ℝ} (hz : z ∈ s) (d : ℝ × ℝ) : 0 ≤ lineHessian f z d := by
  let line : ℝ →ᵃ[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ |>.smulRight d).toLinearMap.toAffineMap + AffineMap.const ℝ ℝ z
  have hLine (r : ℝ) : line r = r • d + z := by simp [line]
  have hContinuous : Continuous line := by simp only [show (⇑line : ℝ → ℝ × ℝ) = _ from funext hLine]; fun_prop
  have hDomain := hs.preimage hContinuous
  have hZero : (0 : ℝ) ∈ line ⁻¹' s := by simpa [hLine] using hz
  have hSlice : ContDiffOn ℝ 2 (f ∘ line) (line ⁻¹' s) := by
    refine hSmooth.comp ?_ (fun _ hr => hr)
    simpa only [show (⇑line : ℝ → ℝ × ℝ) = _ from funext hLine] using
      (show ContDiffOn ℝ 2 (fun r : ℝ => r • d + z) (line ⁻¹' s) by fun_prop)
  have hSecond := convex_second_derivative_nonneg hDomain (hf.comp_affineMap line)
    (fun r hr => ((hSlice r hr).contDiffAt (hDomain.mem_nhds hr)).differentiableAt (by norm_num))
    hZero
  have hComp : f ∘ line = fun r : ℝ => f (r • d + z) := by
    funext r
    simp [hLine]
  rw [hComp] at hSecond
  simpa only [lineHessian, iteratedDeriv_succ (n := 1), iteratedDeriv_one] using hSecond

private theorem lineHessian_quadratic (k : ℝ) (z d : ℝ × ℝ) :
    lineHessian (fun x => k * euclideanSquare x) z d = 2 * k * euclideanSquare d := by
  let ψ (r : ℝ) := k * ((r * d.1 + z.1) ^ 2 + (r * d.2 + z.2) ^ 2)
  let ψ' (r : ℝ) := k * (2 * (r * d.1 + z.1) * d.1 + 2 * (r * d.2 + z.2) * d.2)
  have hDerivative : deriv ψ = ψ' := by
    funext r
    have h₁ := ((hasDerivAt_id r).mul_const d.1).add_const z.1
    have h₂ := ((hasDerivAt_id r).mul_const d.2).add_const z.2
    have h := ((h₁.pow 2 |>.add (h₂.pow 2)).const_mul k).deriv
    change deriv ψ r = _ at h
    rw [h]
    norm_num [ψ']
  have h₁ := (((hasDerivAt_id (0 : ℝ)).mul_const d.1).add_const z.1).const_mul 2 |>.mul_const d.1
  have h₂ := (((hasDerivAt_id (0 : ℝ)).mul_const d.2).add_const z.2).const_mul 2 |>.mul_const d.2
  unfold lineHessian
  change iteratedDeriv 2 ψ 0 = _
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, hDerivative]
  have h := ((h₁.add h₂).const_mul k).deriv
  change deriv ψ' 0 = _ at h
  rw [h]
  simp only [one_mul, euclideanSquare]
  ring

private theorem lineHessian_sub_quadratic {f : (ℝ × ℝ) → ℝ} {z : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f z) (k : ℝ) (d : ℝ × ℝ) :
    lineHessian (fun x => f x - k * euclideanSquare x) z d =
      lineHessian f z d - 2 * k * euclideanSquare d := by
  have hLine : ContDiffAt ℝ 2 (fun r : ℝ => r • d + z) 0 := by fun_prop
  have hfLine : ContDiffAt ℝ 2 (fun r : ℝ => f (r • d + z)) 0 :=
    (show ContDiffAt ℝ 2 f ((0 : ℝ) • d + z) by simpa using hf).comp 0 hLine
  have hqLine : ContDiffAt ℝ 2 (fun r : ℝ => k * euclideanSquare (r • d + z)) 0 := by
    unfold euclideanSquare
    fun_prop
  change iteratedDeriv 2 (fun r : ℝ => f (r • d + z) - k * euclideanSquare (r • d + z)) 0 = _
  rw [iteratedDeriv_fun_sub hfLine hqLine]
  change _ - lineHessian (fun x => k * euclideanSquare x) z d = _
  rw [lineHessian_quadratic]
  rfl

private theorem iteratedDeriv_two_exp {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    iteratedDeriv 2 (fun r => Real.exp (f r)) x =
      Real.exp (f x) * ((deriv f x) ^ 2 + iteratedDeriv 2 f x) := by
  have hDiff : ∀ᶠ r in 𝓝 x, DifferentiableAt ℝ f r :=
    hf.eventually (by norm_num) |>.mono (fun _ hr => hr.differentiableAt (by norm_num))
  have hEq : deriv (fun r => Real.exp (f r)) =ᶠ[𝓝 x] fun r => Real.exp (f r) * deriv f r :=
    hDiff.mono (fun _ h => h.hasDerivAt.exp.deriv)
  have hD := ((hf.differentiableAt (by norm_num)).hasDerivAt.exp.mul
    ((hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasDerivAt).deriv
  change deriv (fun r => Real.exp (f r) * deriv f r) x = _ at hD
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, hEq.deriv_eq, hD,
    iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  ring

private theorem lineHessian_exp_log_floor {s : Set (ℝ × ℝ)} (hs : IsOpen s)
    {w : (ℝ × ℝ) → ℝ} (hw : ContDiffOn ℝ 2 w s) (hpos : ∀ z ∈ s, 0 < w z)
    {k : ℝ} (hconv : ConvexOn ℝ s (fun z => Real.log (w z) - k * euclideanSquare z))
    {z : ℝ × ℝ} (hz : z ∈ s) (d : ℝ × ℝ) :
    (2 * k * euclideanSquare d) * w z ≤ lineHessian w z d := by
  have hLog (p : ℝ × ℝ) (hp : p ∈ s) : ContDiffAt ℝ 2 (fun x => Real.log (w x)) p :=
    ((hw p hp).contDiffAt (hs.mem_nhds hp)).log (hpos p hp).ne'
  have hSmooth : ContDiffOn ℝ 2 (fun p => Real.log (w p) - k * euclideanSquare p) s := by
    refine (fun p hp => ((hLog p hp).sub ?_).contDiffWithinAt)
    unfold euclideanSquare
    fun_prop
  have hNonneg := lineHessian_nonneg_of_convexOn hs hconv hSmooth hz d
  rw [lineHessian_sub_quadratic (hLog z hz)] at hNonneg
  let line := fun r : ℝ => r • d + z
  have hZero : line 0 = z := by simp [line]
  have hLine : ContDiffAt ℝ 2 line 0 := by dsimp [line]; fun_prop
  have hLogLine : ContDiffAt ℝ 2 (fun r => Real.log (w (line r))) 0 :=
    (hZero ▸ hLog z hz).comp 0 hLine
  have hW : (fun r => Real.exp (Real.log (w (line r)))) =ᶠ[𝓝 0] (fun r => w (line r)) := by
    have h : ∀ᶠ r in 𝓝 0, line r ∈ s :=
      hLine.continuousAt (hs.mem_nhds (hZero ▸ hz))
    exact h.mono (fun _ hr => Real.exp_log (hpos _ hr))
  have hEq := iteratedDeriv_two_exp hLogLine
  rw [hW.iteratedDeriv_eq 2, hZero, Real.exp_log (hpos z hz)] at hEq
  change lineHessian w z d = _ at hEq
  rw [hEq]
  rw [mul_comm]
  apply mul_le_mul_of_nonneg_left _ (hpos z hz).le
  exact (sub_nonneg.mp hNonneg).trans (le_add_of_nonneg_left (sq_nonneg _))

private def openUnitTriangle : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ z.1 < z.2 ∧ z.2 < 1}

private theorem isOpen_openUnitTriangle : IsOpen openUnitTriangle := by
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_snd).inter (isOpen_lt continuous_snd continuous_const))

private theorem convex_openUnitTriangle : Convex ℝ openUnitTriangle := by
  intro x hx y hy a b ha hb hab
  change 0 < a * x.1 + b * y.1 ∧ a * x.1 + b * y.1 < a * x.2 + b * y.2 ∧
    a * x.2 + b * y.2 < 1
  change 0 < x.1 ∧ x.1 < x.2 ∧ x.2 < 1 at hx
  change 0 < y.1 ∧ y.1 < y.2 ∧ y.2 < 1 at hy
  rcases ha.eq_or_lt with rfl | ha
  · have : b = 1 := by linarith
    simpa [this] using hy
  · refine ⟨add_pos_of_pos_of_nonneg (mul_pos ha hx.1) (mul_nonneg hb hy.1.le), add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2.1 ha)
      (mul_le_mul_of_nonneg_left hy.2.1.le hb), ?_⟩
    linarith only [mul_lt_mul_of_pos_left hx.2.2 ha, mul_le_mul_of_nonneg_left hy.2.2.le hb, hab]

private theorem normalizedInner_log_convex {β c : ℝ} (hβ : 0 < β) (hc : c ∈ Icc 0 1) :
    ConvexOn ℝ openUnitTriangle (fun z => Real.log (normalizedInner β c z) - 1 / 4 * euclideanSquare z) := by
  let u : (ℝ × ℝ) →ᵃ[ℝ] ℝ := AffineMap.fst
  let v : (ℝ × ℝ) →ᵃ[ℝ] ℝ := AffineMap.snd
  let const (k : ℝ) : (ℝ × ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ k
  have hu (z : ℝ × ℝ) (hz : z ∈ openUnitTriangle) : u z ∈ Ioc (0 : ℝ) 1 :=
    ⟨hz.1, (hz.2.1.trans hz.2.2).le⟩
  have hgap (z : ℝ × ℝ) (hz : z ∈ openUnitTriangle) : (v - u) z ∈ Ioc (0 : ℝ) 1 := by
    change z.2 - z.1 ∈ Ioc (0 : ℝ) 1
    exact ⟨sub_pos.mpr hz.2.1, by linarith [hz.1, hz.2.2]⟩
  have hv₁ (z : ℝ × ℝ) (hz : z ∈ openUnitTriangle) : c * z.2 < 1 :=
    (mul_le_of_le_one_left (hz.1.trans hz.2.1).le hc.2).trans_lt hz.2.2
  have hu₁ (z : ℝ × ℝ) (hz : z ∈ openUnitTriangle) : c * z.1 < 1 :=
    (mul_le_of_le_one_left hz.1.le hc.2).trans_lt (hz.2.1.trans hz.2.2)
  have hleft (z : ℝ × ℝ) (hz : z ∈ openUnitTriangle) : 0 < (const 2 - c • u) z := by
    change 0 < 2 - c * z.1
    linarith [hu₁ z hz]
  have hright (z : ℝ × ℝ) (hz : z ∈ openUnitTriangle) : 0 < (const 2 - c • u - c • v) z := by
    change 0 < 2 - c * z.1 - c * z.2
    linarith [hu₁ z hz, hv₁ z hz]
  have base := D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterResidual.neg_log_sub_square_convex
  have hcu := ConvexOn.smul (show (0 : ℝ) ≤ 2 by norm_num)
    ((base.comp_affineMap u).subset hu convex_openUnitTriangle)
  have hcg := (base.comp_affineMap (v - u)).subset hgap convex_openUnitTriangle
  have hq : ConvexOn ℝ (univ : Set ℝ) (fun t => t ^ 2) := Even.convexOn_pow (by decide)
  have hsq₁ := (hq.comp_affineMap ((2 : ℝ) • u - v)).subset (fun _ _ => mem_univ _) convex_openUnitTriangle
  have hsq₂ := (hq.comp_affineMap u).subset (fun _ _ => mem_univ _) convex_openUnitTriangle
  have hsq := ConvexOn.smul (show (0 : ℝ) ≤ 1 / 4 by norm_num) (hsq₁.add hsq₂)
  have hn := log_quad_affine_convex convex_openUnitTriangle (const 1 - c • v) (fun z hz => by
    change 1 - c * z.2 ∈ Icc (0 : ℝ) 1
    exact ⟨sub_nonneg.mpr (hv₁ z hz).le, sub_le_self _ (mul_nonneg hc.1 (hz.1.trans hz.2.1).le)⟩)
  have hl := neglog_affine_convex convex_openUnitTriangle (const 2 - c • u) hleft
  have hr := neglog_affine_convex convex_openUnitTriangle (const 2 - c • u - c • v) hright
  refine (((((hcu.add hcg).add hsq).add hn).add hl).add hr).add_const (Real.log β) |>.congr ?_
  intro z hz
  have h1 : 0 < z.1 := hz.1
  have h2 : 0 < 2 - c * z.1 := hleft z hz
  have h3 : 0 < z.2 - z.1 := (hgap z hz).1
  have h4 : 0 < 2 - c * z.1 - c * z.2 := hright z hz
  have hN : 0 < (1 - c * z.2) ^ 2 + 3 := by positivity
  change 2 * (-Real.log z.1 - z.1 ^ 2 / 2) +
        (-Real.log (z.2 - z.1) - (z.2 - z.1) ^ 2 / 2) +
        1 / 4 * ((2 * z.1 - z.2) ^ 2 + z.1 ^ 2) + Real.log ((1 - c * z.2) ^ 2 + 3) +
        (-Real.log (2 - c * z.1)) + (-Real.log (2 - c * z.1 - c * z.2)) + Real.log β =
      Real.log (normalizedInner β c z) - 1 / 4 * (z.1 ^ 2 + z.2 ^ 2)
  unfold normalizedInner
  rw [Real.log_mul hβ.ne' (div_pos hN (by positivity)).ne',
    Real.log_div hN.ne' (by positivity : 0 < z.1 ^ 2 * (2 - c * z.1) * (z.2 - z.1) *
      (2 - c * z.1 - c * z.2)).ne',
    Real.log_mul (by positivity) h4.ne', Real.log_mul (by positivity) h3.ne',
    Real.log_mul (by positivity) h2.ne', Real.log_pow]
  ring

private def rationalDomain : Set (ℝ × (ℝ × ℝ)) :=
  {p | 0 < p.2.1 ∧ p.2.1 < p.2.2 ∧ 0 < 2 - p.1 * p.2.1 ∧
    0 < 2 - p.1 * p.2.2 ∧ 0 < 2 - p.1 * p.2.1 - p.1 * p.2.2}

private theorem isOpen_rationalDomain : IsOpen rationalDomain := by
  refine (isOpen_lt continuous_const continuous_snd.fst).inter
    ((isOpen_lt continuous_snd.fst continuous_snd.snd).inter ?_)
  refine (isOpen_lt continuous_const (by fun_prop : Continuous (fun p : ℝ × (ℝ × ℝ) =>
    2 - p.1 * p.2.1))).inter ?_
  exact (isOpen_lt continuous_const (by fun_prop : Continuous (fun p : ℝ × (ℝ × ℝ) =>
    2 - p.1 * p.2.2))).inter (isOpen_lt continuous_const (by fun_prop : Continuous (fun p : ℝ × (ℝ × ℝ) =>
      2 - p.1 * p.2.1 - p.1 * p.2.2)))

private theorem mem_rationalDomain {c : ℝ} (hc : c ∈ Icc 0 1)
    {z : ℝ × ℝ} (hz : z ∈ depthTriangle 1) : (c, z) ∈ rationalDomain := by
  have hcu := (mul_le_of_le_one_left hz.1.le hc.2).trans_lt (hz.2.1.trans_le hz.2.2)
  have hcv := (mul_le_of_le_one_left (hz.1.trans hz.2.1).le hc.2).trans hz.2.2
  exact ⟨hz.1, hz.2.1, by linarith, by linarith, by linarith⟩

private theorem normalizeCost_smoothOn (α β γ : ℝ) :
    ContDiffOn ℝ 2 (fun p : ℝ × (ℝ × ℝ) => normalizeCost α β γ p.1 p.2) rationalDomain := by
  intro p hp
  obtain ⟨hu, huv, hl, ho, hr⟩ : 0 < p.2.1 ∧ p.2.1 < p.2.2 ∧
    0 < 2 - p.1 * p.2.1 ∧ 0 < 2 - p.1 * p.2.2 ∧ 0 < 2 - p.1 * p.2.1 - p.1 * p.2.2 := hp
  have hv := hu.trans huv
  have hgap := sub_pos.mpr huv
  apply ContDiffAt.contDiffWithinAt
  unfold normalizeCost
  dsimp only
  fun_prop (disch := positivity)

private theorem normalizeCost_slice_smoothOn (α β γ c : ℝ) :
    ContDiffOn ℝ 2 (normalizeCost α β γ c)
      ((fun z : ℝ × ℝ => (c, z)) ⁻¹' rationalDomain) := by
  have hMap : ContDiff ℝ 2 (fun z : ℝ × ℝ => (c, z)) := by fun_prop
  have hMapsTo : MapsTo (fun z : ℝ × ℝ => (c, z))
      ((fun z : ℝ × ℝ => (c, z)) ⁻¹' rationalDomain) rationalDomain := fun _ hz => hz
  have hComp := (normalizeCost_smoothOn α β γ).comp hMap.contDiffOn hMapsTo
  exact hComp

private theorem normalizedHessian_continuousAt {α β γ c : ℝ} {z d : ℝ × ℝ}
    (h : (c, z) ∈ rationalDomain) :
    ContinuousAt (fun p : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) =>
      lineHessian (normalizeCost α β γ p.1) p.2.1 p.2.2) (c, z, d) := by
  let f := fun p : ℝ × (ℝ × ℝ) => normalizeCost α β γ p.1 p.2
  let shuffle := fun p : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) => ((p.1, p.2.1), p.2.2)
  have hSmooth := normalizeCost_smoothOn α β γ
  have hJoint := directionalHessian_continuousAt
    (p := ((c, z), d)) ((hSmooth (c, z) h).contDiffAt (isOpen_rationalDomain.mem_nhds h))
  have hshuffle : Continuous shuffle := by dsimp [shuffle]; fun_prop
  refine (hJoint.comp (x := (c, z, d)) hshuffle.continuousAt).congr ?_
  have hEvent : ∀ᶠ p : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) in 𝓝 (c, z, d), (p.1, p.2.1) ∈ rationalDomain :=
    hshuffle.continuousAt.fst (isOpen_rationalDomain.mem_nhds h)
  filter_upwards [hEvent] with p hp
  have hSecond := line_second_eq_second_frechet isOpen_rationalDomain hSmooth hp ((0 : ℝ), p.2.2)
  simpa [lineHessian, shuffle, f, Prod.smul_mk] using hSecond.symm

private theorem lineHessian_add {f g : (ℝ × ℝ) → ℝ} {z : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f z) (hg : ContDiffAt ℝ 2 g z) (d : ℝ × ℝ) :
    lineHessian (fun x => f x + g x) z d = lineHessian f z d + lineHessian g z d := by
  let line := fun r : ℝ => r • d + z
  have hZero : line 0 = z := by simp [line]
  have hLine : ContDiffAt ℝ 2 line 0 := by dsimp [line]; fun_prop
  exact iteratedDeriv_fun_add ((hZero ▸ hf).comp 0 hLine) ((hZero ▸ hg).comp 0 hLine)

private theorem normalizeCost_withoutInner_convex {α γ c : ℝ} (hα : 0 ≤ α) (hγ : 0 ≤ γ)
    (hc : c ∈ Ioc 0 1) : ConvexOn ℝ openUnitTriangle (normalizeCost α 0 γ c) := by
  have hBase : ConvexOn ℝ (depthTriangle 1) (transformedCost α 0 γ) := by
    rcases eq_or_lt_of_le hα with rfl | hα'
    · rcases eq_or_lt_of_le hγ with rfl | hγ'
      · exact (convexOn_const (0 : ℝ) (depthTriangle_convex 1)).congr
          (fun z _ => by simp [transformedCost])
      · exact (transformedCost_strictConvex_of_positive le_rfl le_rfl hγ'.le
          (.inr (.inr hγ'))).convexOn
    · exact (transformedCost_strictConvex_of_positive hα'.le le_rfl hγ
        (.inl hα')).convexOn
  let scale : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
    (c • (LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))).toAffineMap
  have hMap (z : ℝ × ℝ) (hz : z ∈ openUnitTriangle) : scale z ∈ depthTriangle 1 := by
    change 0 < c * z.1 ∧ c * z.1 < c * z.2 ∧ c * z.2 ≤ 1
    exact ⟨mul_pos hc.1 hz.1, mul_lt_mul_of_pos_left hz.2.1 hc.1,
      (mul_le_of_le_one_right hc.1.le hz.2.2.le).trans hc.2⟩
  refine (ConvexOn.smul (pow_nonneg hc.1.le 3)
    ((hBase.comp_affineMap scale).subset hMap convex_openUnitTriangle)).congr ?_
  intro z hz
  exact normalizeCost_eq hc hz.1 hz.2.1 hz.2.2.le

private theorem normalizeCost_split (α β γ c : ℝ) :
    normalizeCost α β γ c =
      fun z => normalizeCost α 0 γ c z + normalizedInner β c z := by
  funext z
  simp only [normalizeCost, normalizedInner, zero_mul, add_zero]
  ring

private theorem normalizeCost_slice_smoothAt {α β γ c : ℝ} {z : ℝ × ℝ}
    (hz : (c, z) ∈ rationalDomain) : ContDiffAt ℝ 2 (normalizeCost α β γ c) z := by
  have hOpen : IsOpen ((fun r : ℝ × ℝ => (c, r)) ⁻¹' rationalDomain) :=
    isOpen_rationalDomain.preimage (by fun_prop)
  have hSmooth := normalizeCost_slice_smoothOn α β γ c
  exact (hSmooth z hz).contDiffAt (hOpen.mem_nhds hz)

private theorem normalizedInner_smoothAt {β c : ℝ} {z : ℝ × ℝ}
    (hz : (c, z) ∈ rationalDomain) : ContDiffAt ℝ 2 (normalizedInner β c) z := by
  have hf := normalizeCost_slice_smoothAt (α := 0) (β := β) (γ := 0) hz
  convert hf using 1
  funext y
  simp [normalizeCost, normalizedInner]

private theorem normalizedInner_hessian_floor {β c : ℝ} (hβ : 0 < β) (hc : c ∈ Icc 0 1)
    {z : ℝ × ℝ} (hz : z ∈ openUnitTriangle) (d : ℝ × ℝ) :
    3 * β * euclideanSquare d / (8 * z.1 ^ 2 * (z.2 - z.1)) ≤
      lineHessian (normalizedInner β c) z d := by
  have hPos (p : ℝ × ℝ) (hp : p ∈ openUnitTriangle) : 0 < normalizedInner β c p := by
    have hu := hp.1
    have hgap := sub_pos.mpr hp.2.1
    exact (by positivity : 0 < 3 * β / (4 * p.1 ^ 2 * (p.2 - p.1))).trans_le
      (normalizedInner_pointwise_floor hβ.le hc hu hp.2.1 hp.2.2.le)
  have hSmooth : ContDiffOn ℝ 2 (normalizedInner β c) openUnitTriangle :=
    fun p hp => (normalizedInner_smoothAt
      (mem_rationalDomain hc ⟨hp.1, hp.2.1, hp.2.2.le⟩)).contDiffWithinAt
  refine le_trans ?_ (lineHessian_exp_log_floor isOpen_openUnitTriangle hSmooth hPos
    (normalizedInner_log_convex hβ hc) hz d)
  have hFloor := normalizedInner_pointwise_floor hβ.le hc hz.1 hz.2.1 hz.2.2.le
  have hSquare : 0 ≤ euclideanSquare d := by unfold euclideanSquare; positivity
  calc
    _ = (2 * (1 / 4) * euclideanSquare d) * (3 * β / (4 * z.1 ^ 2 * (z.2 - z.1))) := by
      field_simp [hz.1.ne', (sub_pos.mpr hz.2.1).ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hFloor (by positivity)

private theorem normalizedHessian_floor_open {α β γ c : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hγ : 0 ≤ γ) (hc : c ∈ Ioc 0 1) {z : ℝ × ℝ} (hz : z ∈ openUnitTriangle) (d : ℝ × ℝ) :
    3 * β * euclideanSquare d / (8 * z.1 ^ 2 * (z.2 - z.1)) ≤
      lineHessian (normalizeCost α β γ c) z d := by
  have hDomain : ∀ y ∈ openUnitTriangle, (c, y) ∈ rationalDomain :=
    fun y hy => mem_rationalDomain ⟨hc.1.le, hc.2⟩ ⟨hy.1, hy.2.1, hy.2.2.le⟩
  have hBase := normalizeCost_withoutInner_convex hα hγ hc
  have hSmooth : ContDiffOn ℝ 2 (normalizeCost α 0 γ c) openUnitTriangle :=
    fun y hy => (normalizeCost_slice_smoothAt (hDomain y hy)).contDiffWithinAt
  have hBase'' := lineHessian_nonneg_of_convexOn isOpen_openUnitTriangle hBase hSmooth hz d
  have hBase' := normalizeCost_slice_smoothAt (α := α) (β := 0) (γ := γ) (hDomain z hz)
  have hInner := normalizedInner_smoothAt (β := β) (hDomain z hz)
  calc
    _ ≤ lineHessian (normalizedInner β c) z d :=
      normalizedInner_hessian_floor hβ ⟨hc.1.le, hc.2⟩ hz d
    _ ≤ lineHessian (normalizeCost α β γ c) z d := by
      rw [normalizeCost_split, lineHessian_add hBase' hInner]
      exact le_add_of_nonneg_left hBase''

private theorem le_on_capped_triangle {f g : (ℝ × ℝ) → ℝ} {z : ℝ × ℝ}
    (hz : z ∈ depthTriangle 1) (hf : ContinuousAt f z) (hg : ContinuousAt g z)
    (h : ∀ y ∈ openUnitTriangle, f y ≤ g y) : f z ≤ g z := by
  have hScale : Tendsto (fun r : ℝ => r • z) (𝓝[<] 1) (𝓝 z) := by
    have hCont : Continuous (fun r : ℝ => r • z) := by fun_prop
    simpa only [one_smul] using (hCont.continuousAt (x := (1 : ℝ))).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto (hf.tendsto.comp hScale) (hg.tendsto.comp hScale)
  have hPositive : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (show (0 : ℝ) < (1 : ℝ) by norm_num))
  filter_upwards [self_mem_nhdsWithin (s := Iio (1 : ℝ)), hPositive] with r hr hpos
  apply h (r • z)
  change 0 < r * z.1 ∧ r * z.1 < r * z.2 ∧ r * z.2 < 1
  exact ⟨mul_pos hpos hz.1, mul_lt_mul_of_pos_left hz.2.1 hpos,
    (mul_le_of_le_one_right hpos.le hz.2.2).trans_lt hr⟩

private theorem normalizedHessian_floor {α β γ c : ℝ} (hα : 0 ≤ α) (hβ : 0 < β)
    (hγ : 0 ≤ γ) (hc : c ∈ Icc 0 1) {z : ℝ × ℝ} (hz : z ∈ depthTriangle 1) (d : ℝ × ℝ) :
    3 * β * euclideanSquare d / (8 * z.1 ^ 2 * (z.2 - z.1)) ≤
      lineHessian (normalizeCost α β γ c) z d := by
  have hCont (t : ℝ) (ht : t ∈ Icc 0 1) :
      ContinuousAt (fun y => lineHessian (normalizeCost α β γ t) y d) z := by
    have hMap : ContinuousAt (fun y => (t, y, d)) z := by fun_prop
    exact (normalizedHessian_continuousAt (α := α) (β := β) (γ := γ) (d := d)
      (mem_rationalDomain ht hz)).comp (x := z) hMap
  have hFloorCont : ContinuousAt (fun y : ℝ × ℝ => 3 * β * euclideanSquare d /
      (8 * y.1 ^ 2 * (y.2 - y.1))) z := by
    have hu : 0 < z.1 := hz.1
    have hg := sub_pos.mpr hz.2.1
    fun_prop (disch := positivity)
  have hPos (t : ℝ) (ht : t ∈ Ioc 0 1) :
      3 * β * euclideanSquare d / (8 * z.1 ^ 2 * (z.2 - z.1)) ≤
        lineHessian (normalizeCost α β γ t) z d :=
    le_on_capped_triangle hz hFloorCont (hCont t ⟨ht.1.le, ht.2⟩)
      (fun _ hy => normalizedHessian_floor_open hα hβ hγ ht hy d)
  rcases hc.1.eq_or_lt with hc₀ | hc₀
  · subst c
    have hAt : ContinuousAt (fun t : ℝ => lineHessian (normalizeCost α β γ t) z d) 0 := by
      have hMap : ContinuousAt (fun t : ℝ => (t, z, d)) 0 := by fun_prop
      exact (normalizedHessian_continuousAt (α := α) (β := β) (γ := γ) (d := d)
        (mem_rationalDomain ⟨le_rfl, zero_le_one⟩ hz)).comp (x := (0 : ℝ)) hMap
    have hLimit : Tendsto (fun t : ℝ => lineHessian (normalizeCost α β γ t) z d) (𝓝[>] 0)
        (𝓝 (lineHessian (normalizeCost α β γ 0) z d)) :=
      hAt.tendsto.mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hLimit ?_
    have hLe : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1 :=
      nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < (1 : ℝ) by norm_num))
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hLe] with t ht ht₁
    exact hPos t ⟨ht, ht₁⟩
  · exact hPos c ⟨hc₀, hc.2⟩

/-- A legal normalized depth pair together with a Euclidean unit direction. -/
def cappedUnitDirections : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {p | p.1 ∈ depthTriangle 1 ∧ euclideanSquare p.2 = 1}

private def separatedDirections (δ : ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {p | δ ≤ p.1.1 ∧ δ ≤ p.1.2 - p.1.1 ∧ p.1.2 ≤ 1 ∧ euclideanSquare p.2 = 1}

private theorem separatedDirections_subset {δ : ℝ} (hδ : 0 < δ) :
    separatedDirections δ ⊆ cappedUnitDirections := by
  rintro ⟨z, d⟩ ⟨hu, hg, hv, hd⟩
  exact ⟨⟨hδ.trans_le hu, sub_pos.mp (hδ.trans_le hg), hv⟩, hd⟩

private theorem separatedDirections_isCompact {δ : ℝ} (hδ : 0 < δ) :
    IsCompact (separatedDirections δ) := by
  let X := (ℝ × ℝ) × (ℝ × ℝ)
  have hClosed : IsClosed (separatedDirections δ) :=
    (isClosed_le continuous_const (by fun_prop : Continuous (fun p : X => p.1.1))).inter
      ((isClosed_le continuous_const (by fun_prop : Continuous (fun p : X => p.1.2 - p.1.1))).inter
        ((isClosed_le (by fun_prop : Continuous (fun p : X => p.1.2)) continuous_const).inter
          (isClosed_eq (by unfold euclideanSquare; fun_prop : Continuous (fun p : X =>
            euclideanSquare p.2)) continuous_const)))
  let box : Set X := (Icc 0 1 ×ˢ Icc 0 1) ×ˢ (Icc (-1) 1 ×ˢ Icc (-1) 1)
  have hBox : IsCompact box := (isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_Icc.prod isCompact_Icc)
  apply hBox.of_isClosed_subset hClosed
  rintro ⟨z,d⟩ hp
  obtain ⟨⟨hu, huv, hv⟩, hd⟩ := separatedDirections_subset hδ hp
  change d.1 ^ 2 + d.2 ^ 2 = 1 at hd
  exact ⟨⟨⟨hu.le, huv.le.trans hv⟩, ⟨(hu.trans huv).le,hv⟩⟩,
     ⟨abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg d.2]) zero_le_one,
       abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg d.1]) zero_le_one⟩⟩

private theorem compact_normalizedHessian_localization {α β γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ) :
    ∃ δ > 0, (separatedDirections δ).Nonempty ∧
      ∀ c ∈ Icc (0 : ℝ) 1, sInf ((fun p => lineHessian (normalizeCost α β γ c) p.1 p.2) ''
        separatedDirections δ) ∈
          {m | IsLeast ((fun p => lineHessian (normalizeCost α β γ c) p.1 p.2) ''
            cappedUnitDirections) m} := by
  let p₀ : (ℝ × ℝ) × (ℝ × ℝ) := ((1/3, 2/3), (1, 0))
  have hp₀ : p₀.1 ∈ depthTriangle 1 := by change 0 < (1:ℝ)/3 ∧ 1/3 < 2/3 ∧ 2/3 ≤ 1; norm_num
  let H := fun c (p : (ℝ × ℝ) × (ℝ × ℝ)) => lineHessian (normalizeCost α β γ c) p.1 p.2
  have hTrial : ContinuousOn (fun c => H c p₀) (Icc 0 1) := by
    intro c hc
    have hMap : ContinuousAt (fun r : ℝ => (r, p₀)) c := by fun_prop
    exact ((normalizedHessian_continuousAt (α := α) (β := β) (γ := γ) (d := p₀.2)
      (mem_rationalDomain hc hp₀)).comp (x := c) hMap).continuousWithinAt
  obtain ⟨c₀, hc₀, hUpper⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)) hTrial
  let A := max 1 (H c₀ p₀)
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left ..)
  let δ := min (1 / 4) (3 * β / (16 * A))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hpδ : p₀ ∈ separatedDirections δ := by
    have hδ₁ : δ ≤ 1 / 4 := min_le_left ..
    change δ ≤ (1:ℝ)/3 ∧ δ ≤ 2/3 - 1/3 ∧ 2/3 ≤ 1 ∧ (1:ℝ)^2 + 0^2 = 1
    exact ⟨by linarith, by linarith, by norm_num, by norm_num⟩
  refine ⟨δ, hδ, ⟨p₀, hpδ⟩, ?_⟩
  intro c hc
  have hH : ContinuousOn (H c) (separatedDirections δ) := by
    intro p hp
    have hMap : ContinuousAt (fun q => (c,q)) p := by fun_prop
    exact ((normalizedHessian_continuousAt (α := α) (β := β) (γ := γ) (d := p.2)
      (mem_rationalDomain hc (separatedDirections_subset hδ hp).1)).comp (x := p) hMap).continuousWithinAt
  obtain ⟨p, hp, hVal, hMin⟩ := (separatedDirections_isCompact hδ).exists_sInf_image_eq_and_le
    ⟨p₀, hpδ⟩ hH
  change IsLeast (H c '' cappedUnitDirections) (sInf (H c '' separatedDirections δ))
  rw [hVal]
  refine ⟨⟨p, separatedDirections_subset hδ hp, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  by_cases hqδ : q ∈ separatedDirections δ
  · exact hMin q hqδ
  have hBound : H c p ≤ A :=
    (hMin p₀ hpδ).trans ((hUpper hc).trans (le_max_right ..))
  obtain ⟨⟨hu, huv, hv⟩, hd⟩ := hq
  have hu' : q.1.1 ≤ 1 := huv.le.trans hv
  have hg' : q.1.2 - q.1.1 ≤ 1 := by linarith
  have hgap : 0 < q.1.2 - q.1.1 := sub_pos.mpr huv
  have hprod : q.1.1 ^ 2 * (q.1.2 - q.1.1) ≤ δ := by
    by_cases huδ : δ ≤ q.1.1
    · have hgδ : q.1.2 - q.1.1 < δ := lt_of_not_ge (fun hgδ => hqδ ⟨huδ,hgδ,hv,hd⟩)
      exact (mul_le_of_le_one_left hgap.le (by nlinarith [mul_nonneg hu.le (sub_nonneg.mpr hu')])).trans hgδ.le
    · have hU : q.1.1 ^ 2 ≤ q.1.1 := by nlinarith [mul_nonneg hu.le (sub_nonneg.mpr hu')]
      exact ((mul_le_of_le_one_right (sq_nonneg _) hg').trans hU).trans (le_of_not_ge huδ)
  have hFloor := normalizedHessian_floor hα hβ hγ hc ⟨hu, huv, hv⟩ q.2
  rw [hd, mul_one] at hFloor
  have hCut : A ≤ 3 * β / (8 * q.1.1 ^ 2 * (q.1.2 - q.1.1)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hδA : δ * (16 * A) ≤ 3 * β := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
    nlinarith only [hδA, mul_le_mul_of_nonneg_right hprod (show 0 ≤ 8 * A by positivity),
      mul_nonneg hδ.le hA.le]
  exact hBound.trans (hCut.trans hFloor)

private def optimalNormalizedHessian (α β γ c : ℝ) : ℝ :=
  sInf ((fun p => lineHessian (normalizeCost α β γ c) p.1 p.2) '' cappedUnitDirections)

private theorem optimalNormalizedHessian_isLeast {α β γ c : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hc : c ∈ Icc 0 1) :
    IsLeast ((fun p => lineHessian (normalizeCost α β γ c) p.1 p.2) '' cappedUnitDirections)
      (optimalNormalizedHessian α β γ c) := by
  obtain ⟨_, _, _, h⟩ := compact_normalizedHessian_localization hα hβ hγ
  have hMin := h c hc
  rw [optimalNormalizedHessian, hMin.csInf_eq]
  exact hMin

private theorem optimalNormalizedHessian_tendsto {α β γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ) :
    Tendsto (optimalNormalizedHessian α β γ) (𝓝[>] 0)
      (𝓝 (optimalNormalizedHessian α β γ 0)) := by
  obtain ⟨δ, hδ, hne, hLoc⟩ := compact_normalizedHessian_localization hα hβ hγ
  let H := fun p : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) =>
    lineHessian (normalizeCost α β γ p.1) p.2.1 p.2.2
  have hCont : ContinuousOn H (Icc 0 1 ×ˢ separatedDirections δ) := by
    intro p hp
    exact (normalizedHessian_continuousAt
      (mem_rationalDomain hp.1 (separatedDirections_subset hδ hp.2).1)).continuousWithinAt
  have hLocEq (c : ℝ) (hc : c ∈ Icc 0 1) :
      optimalNormalizedHessian α β γ c =
        sInf ((fun p => H (c, p)) '' separatedDirections δ) := (hLoc c hc).csInf_eq
  have hNear : ∀ᶠ c : ℝ in 𝓝[>] 0, c ∈ Icc 0 1 := by
    have hUpper : ∀ᶠ c : ℝ in 𝓝[>] 0, c ≤ 1 :=
      nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hUpper] with c hc hc₁
    exact ⟨hc.le, hc₁⟩
  have hId : Tendsto (id : ℝ → ℝ) (𝓝[>] 0) (𝓝[Icc 0 1] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within id
      (tendsto_id.mono_left nhdsWithin_le_nhds) hNear
  rw [hLocEq 0 ⟨le_rfl, zero_le_one⟩]
  exact ((compactInf_continuousWithin_zero (separatedDirections_isCompact hδ)
    hne zero_le_one hCont).comp hId).congr' (hNear.mono (fun t ht => (hLocEq t ht).symm))

private theorem lineHessian_smul {f : (ℝ × ℝ) → ℝ} {s : Set (ℝ × ℝ)}
    (hs : IsOpen s) (hf : ContDiffOn ℝ 2 f s) {z : ℝ × ℝ} (hz : z ∈ s)
    (k : ℝ) (d : ℝ × ℝ) :
    lineHessian f z (k • d) = k ^ 2 * lineHessian f z d := by
  unfold lineHessian
  rw [line_second_eq_second_frechet hs hf hz, line_second_eq_second_frechet hs hf hz]
  exact (iteratedFDeriv ℝ 2 f z).map_smul_univ (fun _ => k) (fun _ => d) |>.trans
    (by simp [Finset.prod_const])

private theorem normalized_convex_of_hessian_lower {α β γ c m : ℝ} (hc : c ∈ Icc 0 1)
    (hLower : ∀ p ∈ cappedUnitDirections,
      m ≤ lineHessian (normalizeCost α β γ c) p.1 p.2) :
    ConvexOn ℝ (depthTriangle 1) (fun z => normalizeCost α β γ c z - m / 2 * euclideanSquare z) := by
  let S := (fun z : ℝ × ℝ => (c, z)) ⁻¹' rationalDomain
  have hMap : Continuous (fun z : ℝ × ℝ => (c, z)) := by fun_prop
  have hu : IsOpen S := isOpen_rationalDomain.preimage hMap
  have hsub : depthTriangle 1 ⊆ S := fun _ hz => mem_rationalDomain hc hz
  have hf : ContDiffOn ℝ 2 (normalizeCost α β γ c) S :=
    normalizeCost_slice_smoothOn α β γ c
  have hSmooth : ContDiffOn ℝ 2 (fun z => normalizeCost α β γ c z - m / 2 * euclideanSquare z) S := by
    apply hf.sub
    unfold euclideanSquare
    fun_prop
  apply convexOn_of_directional_second_nonneg hu hsub (depthTriangle_convex 1) hSmooth
  intro z hz d
  rw [← line_second_eq_second_frechet hu hSmooth (hsub hz) d]
  change 0 ≤ lineHessian (fun z => normalizeCost α β γ c z - m / 2 * euclideanSquare z) z d
  rw [lineHessian_sub_quadratic (normalizeCost_slice_smoothAt (hsub hz))]
  by_cases hd : d = 0
  · subst d
    simp [euclideanSquare, lineHessian, iteratedDeriv_const]
  have hdPos : 0 < euclideanSquare d := by
    unfold euclideanSquare
    by_contra! h
    have h₁ : d.1 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg d.2]
    have h₂ : d.2 = 0 := by nlinarith [sq_nonneg d.1, sq_nonneg d.2]
    exact hd (Prod.ext h₁ h₂)
  let r := Real.sqrt (euclideanSquare d)
  have hr : 0 < r := Real.sqrt_pos.mpr hdPos
  have hr₂ : r ^ 2 = euclideanSquare d := Real.sq_sqrt hdPos.le
  have hEq (k : ℝ) (v : ℝ × ℝ) : euclideanSquare (k • v) = k ^ 2 * euclideanSquare v := by
    change (k * v.1) ^ 2 + (k * v.2) ^ 2 = k ^ 2 * (v.1 ^ 2 + v.2 ^ 2)
    ring
  have hUnit : euclideanSquare (r⁻¹ • d) = 1 := by
    rw [hEq, ← hr₂, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hr.ne')]
  have hScale : r • (r⁻¹ • d) = d := by simp [smul_smul, hr.ne']
  have h := hLower (z, r⁻¹ • d) ⟨hz,hUnit⟩
  have hscaled := mul_le_mul_of_nonneg_left h (sq_nonneg r)
  rw [← lineHessian_smul hu hf (hsub hz), hScale, hr₂] at hscaled
  linarith only [hscaled]

private theorem hessian_lower_of_normalized_convex {α β γ c m : ℝ} (hc : c ∈ Icc 0 1)
    (h : ConvexOn ℝ (depthTriangle 1) (fun z => normalizeCost α β γ c z - m / 2 * euclideanSquare z)) :
    ∀ p ∈ cappedUnitDirections, m ≤ lineHessian (normalizeCost α β γ c) p.1 p.2 := by
  rintro ⟨z, d⟩ ⟨hz, hd⟩
  have hSub : openUnitTriangle ⊆ depthTriangle 1 :=
    fun _ hx => ⟨hx.1, hx.2.1, hx.2.2.le⟩
  have hSmooth (y : ℝ × ℝ) (hy : y ∈ depthTriangle 1) :
      ContDiffAt ℝ 2 (normalizeCost α β γ c) y :=
    normalizeCost_slice_smoothAt (mem_rationalDomain hc hy)
  have hSubSmooth : ContDiffOn ℝ 2 (fun y => normalizeCost α β γ c y - m / 2 * euclideanSquare y)
      openUnitTriangle := by
    intro y hy
    have hQ : ContDiffAt ℝ 2 (fun y => m / 2 * euclideanSquare y) y := by
      unfold euclideanSquare
      fun_prop
    exact ((hSmooth y (hSub hy)).sub hQ).contDiffWithinAt
  have hMap : ContinuousAt (fun y => (c, y, d)) z := by fun_prop
  have hCont : ContinuousAt (fun y => lineHessian (normalizeCost α β γ c) y d) z := by
    exact (normalizedHessian_continuousAt (α := α) (β := β) (γ := γ) (d := d)
      (mem_rationalDomain hc hz)).comp (x := z) hMap
  have hLeft : ContinuousAt (fun _ : ℝ × ℝ => m) z := continuousAt_const
  apply le_on_capped_triangle hz hLeft hCont
  intro y hy
  have hh := lineHessian_nonneg_of_convexOn isOpen_openUnitTriangle
    (h.subset hSub convex_openUnitTriangle) hSubSmooth hy d
  rw [lineHessian_sub_quadratic (hSmooth y (hSub hy)), hd] at hh
  linarith only [hh]

private theorem normalize_modulus_iff {α β γ c m : ℝ} (hc : c ∈ Ioc 0 1) :
    ConvexOn ℝ (depthTriangle c) (fun z => transformedCost α β γ z - m / 2 * euclideanSquare z) ↔
      ConvexOn ℝ (depthTriangle 1)
        (fun z => normalizeCost α β γ c z - (c ^ 5 * m) / 2 * euclideanSquare z) := by
  let scale (r : ℝ) : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ) :=
    (r • (LinearMap.id : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ))).toAffineMap
  have hScale (z : ℝ × ℝ) (hz : z ∈ depthTriangle 1) : scale c z ∈ depthTriangle c := by
    change 0 < c * z.1 ∧ c * z.1 < c * z.2 ∧ c * z.2 ≤ c
    exact ⟨mul_pos hc.1 hz.1, mul_lt_mul_of_pos_left hz.2.1 hc.1,
      mul_le_of_le_one_right hc.1.le hz.2.2⟩
  have hInv (z : ℝ × ℝ) (hz : z ∈ depthTriangle c) : scale c⁻¹ z ∈ depthTriangle 1 := by
    change 0 < c⁻¹ * z.1 ∧ c⁻¹ * z.1 < c⁻¹ * z.2 ∧ c⁻¹ * z.2 ≤ 1
    exact ⟨mul_pos (inv_pos.mpr hc.1) hz.1, mul_lt_mul_of_pos_left hz.2.1 (inv_pos.mpr hc.1),
      (mul_le_mul_of_nonneg_left hz.2.2 (inv_nonneg.mpr hc.1.le)).trans_eq
        (inv_mul_cancel₀ hc.1.ne')⟩
  have hEq (z : ℝ × ℝ) (hz : z ∈ depthTriangle 1) :
      c ^ 3 * (transformedCost α β γ (scale c z) - m / 2 * euclideanSquare (scale c z)) =
        normalizeCost α β γ c z - (c ^ 5 * m) / 2 * euclideanSquare z := by
    have hh := normalizeCost_eq (α := α) (β := β) (γ := γ) hc hz.1 hz.2.1 hz.2.2
    have hPoint : scale c z = (c * z.1, c * z.2) := rfl
    rw [hPoint, ← hh]
    unfold euclideanSquare
    dsimp only
    ring
  constructor
  · intro h
    exact (ConvexOn.smul (pow_nonneg hc.1.le 3)
      ((h.comp_affineMap (scale c)).subset hScale (depthTriangle_convex 1))).congr hEq
  · intro h
    refine (ConvexOn.smul (inv_nonneg.mpr (pow_nonneg hc.1.le 3))
      ((h.comp_affineMap (scale c⁻¹)).subset hInv (depthTriangle_convex c))).congr ?_
    intro z hz
    have hx : scale c (scale c⁻¹ z) = z := by
      change (c * (c⁻¹ * z.1), c * (c⁻¹ * z.2)) = z
      simp [hc.1.ne']
    have h' := hEq (scale c⁻¹ z) (hInv z hz)
    rw [hx] at h'
    change (c ^ 3)⁻¹ * (normalizeCost α β γ c (scale c⁻¹ z) -
      (c ^ 5 * m) / 2 * euclideanSquare (scale c⁻¹ z)) = _
    rw [← h', ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hc.1.ne'), one_mul]

private def optimalPhysicalModulus (α β γ c : ℝ) : ℝ :=
  sSup {m | ConvexOn ℝ (depthTriangle c)
    (fun z => transformedCost α β γ z - m / 2 * euclideanSquare z)}

private theorem optimalPhysicalModulus_mul {α β γ c : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ) (hc : c ∈ Ioc 0 1) :
    c ^ 5 * optimalPhysicalModulus α β γ c = optimalNormalizedHessian α β γ c := by
  let m := optimalNormalizedHessian α β γ c
  have hc' : c ∈ Icc 0 1 := ⟨hc.1.le, hc.2⟩
  have hPow : 0 < c ^ 5 := pow_pos hc.1 _
  have hMin := optimalNormalizedHessian_isLeast hα hβ hγ hc'
  have hLower (p : (ℝ × ℝ) × (ℝ × ℝ)) (hp : p ∈ cappedUnitDirections) :
      m ≤ lineHessian (normalizeCost α β γ c) p.1 p.2 :=
    hMin.2 ⟨p, hp, rfl⟩
  have hm := normalized_convex_of_hessian_lower hc' hLower
  have hNorm : c ^ 5 * (m / c ^ 5) = m := by field_simp [hc.1.ne']
  have hMax : IsGreatest {k | ConvexOn ℝ (depthTriangle c)
      (fun z => transformedCost α β γ z - k / 2 * euclideanSquare z)} (m / c ^ 5) := by
    constructor
    · apply (normalize_modulus_iff hc).mpr
      rw [hNorm]
      exact hm
    · intro k hk
      have hBound := hessian_lower_of_normalized_convex hc' ((normalize_modulus_iff hc).mp hk)
      obtain ⟨p, hp, hpEq⟩ := hMin.1
      have hp' := hBound p hp
      change lineHessian (normalizeCost α β γ c) p.1 p.2 = m at hpEq
      rw [hpEq] at hp'
      exact (le_div_iff₀ hPow).mpr (by simpa [mul_comm] using hp')
  rw [optimalPhysicalModulus, hMax.csSup_eq]
  exact hNorm

private theorem optimalPhysicalModulus_tendsto {α β γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ) :
    Tendsto (fun c => c ^ 5 * optimalPhysicalModulus α β γ c) (𝓝[>] 0)
      (𝓝 (optimalNormalizedHessian α β γ 0)) := by
  refine (optimalNormalizedHessian_tendsto hα hβ hγ).congr' ?_
  have hUpper : ∀ᶠ c : ℝ in 𝓝[>] 0, c ≤ 1 :=
    nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hUpper] with c hc hc₁
  exact (optimalPhysicalModulus_mul hα hβ hγ ⟨hc,hc₁⟩).symm

private theorem normalizeCost_zero_scale (α β γ : ℝ) {k : ℝ} (hk : 0 < k)
    {z : ℝ × ℝ} (hu : 0 < z.1) (huv : z.1 < z.2) :
    normalizeCost α β γ 0 (k • z) = (k ^ 3)⁻¹ * normalizeCost α β γ 0 z := by
  obtain ⟨u, v⟩ := z
  have hv := hu.trans huv
  have hgap := sub_pos.mpr huv
  change normalizeCost α β γ 0 (k * u, k * v) = _
  rw [normalizeCost_zero (mul_pos hk hu) (mul_lt_mul_of_pos_left huv hk), normalizeCost_zero hu huv]
  dsimp only at hu huv hv hgap
  rw [show k * v - k * u = k * (v - u) by ring]
  field_simp [hk.ne', hu.ne', hv.ne', hgap.ne']

private theorem eventually_positive_along_line {z d : ℝ × ℝ} (hz : z ∈ depthTriangle 1) :
    ∀ᶠ r : ℝ in 𝓝 0, 0 < (r • d + z).1 ∧ (r • d + z).1 < (r • d + z).2 := by
  have hLine : ContinuousAt (fun r : ℝ => r • d + z) 0 := by fun_prop
  have hs : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} :=
    (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_snd)
  exact hLine (hs.mem_nhds (by simpa using And.intro hz.1 hz.2.1))

private theorem normalizeCost_zero_hessian_scale (α β γ : ℝ)
    {k : ℝ} (hk : 0 < k) {z : ℝ × ℝ} (hz : z ∈ depthTriangle 1) (d : ℝ × ℝ) :
    lineHessian (normalizeCost α β γ 0) (k • z) d =
      (k ^ 5)⁻¹ * lineHessian (normalizeCost α β γ 0) z d := by
  let f := normalizeCost α β γ 0
  let line := fun r : ℝ => r • (k⁻¹ • d) + z
  have h0 : line 0 = z := by simp [line]
  have hEq : (fun r : ℝ => f (r • d + k • z)) =ᶠ[𝓝 0] (fun r => (k ^ 3)⁻¹ * f (line r)) := by
    filter_upwards [eventually_positive_along_line (d := k⁻¹ • d) hz] with r hr
    have heq : k • line r = r • d + k • z := by
      dsimp [line]
      rw [smul_add, smul_comm k r, smul_smul k k⁻¹ d, mul_inv_cancel₀ hk.ne', one_smul]
    rw [← heq]
    exact normalizeCost_zero_scale α β γ hk hr.1 hr.2
  have hSmooth := normalizeCost_slice_smoothAt (α := α) (β := β) (γ := γ)
    (mem_rationalDomain ⟨le_rfl, zero_le_one⟩ hz)
  have hSmoothLine : ContDiffAt ℝ 2 line 0 := by dsimp [line]; fun_prop
  have hfLine : ContDiffAt ℝ 2 (fun r => f (line r)) 0 := (h0 ▸ hSmooth).comp 0 hSmoothLine
  change iteratedDeriv 2 (fun r : ℝ => f (r • d + k • z)) 0 = _
  rw [hEq.iteratedDeriv_eq 2, iteratedDeriv_const_mul (k ^ 3)⁻¹ hfLine]
  change (k ^ 3)⁻¹ * lineHessian f z (k⁻¹ • d) = _
  let S := (fun w : ℝ × ℝ => ((0 : ℝ), w)) ⁻¹' rationalDomain
  have hMap : Continuous (fun w : ℝ × ℝ => ((0 : ℝ), w)) := by fun_prop
  have hOpen : IsOpen S := isOpen_rationalDomain.preimage hMap
  have hDiff : ContDiffOn ℝ 2 f S := normalizeCost_slice_smoothOn α β γ 0
  have hMem : z ∈ S := mem_rationalDomain ⟨le_rfl, zero_le_one⟩ hz
  rw [lineHessian_smul hOpen hDiff hMem]
  field_simp [hk.ne']
  rfl

def capEdgeUnitDirections : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {p ∈ cappedUnitDirections | p.1.2 = 1}

private theorem limitHessian_compare_edge {α β γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ) {p : (ℝ × ℝ) × (ℝ × ℝ)}
    (hp : p ∈ cappedUnitDirections) :
    let H := fun q : (ℝ × ℝ) × (ℝ × ℝ) => lineHessian (normalizeCost α β γ 0) q.1 q.2
    ∃ q ∈ capEdgeUnitDirections, H q ≤ H p ∧ (p.1.2 < 1 → H q < H p) := by
  intro H
  let v := p.1.2
  have hv : 0 < v := hp.1.1.trans hp.1.2.1
  let q := (v⁻¹ • p.1, p.2)
  have hq : q ∈ capEdgeUnitDirections := by
    change ((v⁻¹ • p.1) ∈ depthTriangle 1 ∧ euclideanSquare p.2 = 1) ∧
      v⁻¹ * v = 1
    have htop := inv_mul_cancel₀ hv.ne'
    refine ⟨⟨⟨mul_pos (inv_pos.mpr hv) hp.1.1,
      mul_lt_mul_of_pos_left hp.1.2.1 (inv_pos.mpr hv), htop.le⟩, hp.2⟩, htop⟩
  have hpq : v • q.1 = p.1 := by simp [q, smul_smul, hv.ne']
  have hEq := normalizeCost_zero_hessian_scale α β γ hv hq.1.1 q.2
  rw [hpq] at hEq
  change H p = (v ^ 5)⁻¹ * H q at hEq
  have hpos : 0 < H q := by
    have hFloor := normalizedHessian_floor hα hβ hγ ⟨le_rfl, zero_le_one⟩ hq.1.1 q.2
    rw [hq.1.2] at hFloor
    have hu := hq.1.1.1
    have hg := sub_pos.mpr hq.1.1.2.1
    exact (by positivity : 0 < 3 * β * 1 / (8 * q.1.1 ^ 2 * (q.1.2 - q.1.1))).trans_le hFloor
  have hCoeff : 1 ≤ (v ^ 5)⁻¹ :=
    (one_le_inv₀ (pow_pos hv 5)).mpr (pow_le_one₀ hv.le hp.1.2.2)
  refine ⟨q, hq, ?_, ?_⟩
  · rw [hEq]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hCoeff hpos.le
  · intro hv₁
    have hCoeffStrict : 1 < (v ^ 5)⁻¹ :=
      (one_lt_inv₀ (pow_pos hv 5)).mpr (pow_lt_one₀ hv.le hv₁ (by norm_num))
    rw [hEq]
    simpa only [one_mul] using mul_lt_mul_of_pos_right hCoeffStrict hpos

private theorem limitHessian_isLeast_on_edge {α β γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 < β) (hγ : 0 ≤ γ) :
    IsLeast ((fun p => lineHessian (normalizeCost α β γ 0) p.1 p.2) '' capEdgeUnitDirections)
      (optimalNormalizedHessian α β γ 0) := by
  have hMin := optimalNormalizedHessian_isLeast hα hβ hγ ⟨le_rfl, zero_le_one⟩
  obtain ⟨p, hp, hOpt⟩ := hMin.1
  obtain ⟨q, hq, hle, _⟩ := limitHessian_compare_edge hα hβ hγ hp
  refine ⟨⟨q, hq, ?_⟩, ?_⟩
  · exact le_antisymm (hle.trans_eq hOpt) (hMin.2 ⟨q, hq.1, rfl⟩)
  · rintro _ ⟨r, hr, rfl⟩
    exact hMin.2 ⟨r, hr.1, rfl⟩

/-- The rational cost obtained by removing the common inverse cube of the cap. -/
def limitingCost (α β γ : ℝ) (z : ℝ × ℝ) : ℝ :=
  let u := z.1
  let v := z.2
  α * (1 / (u ^ 2 * v) + 1 / (u * v ^ 2)) + β / (u ^ 2 * (v - u)) + γ / (v ^ 2 * (v - u))

private theorem limitingHessian_eq {α β γ : ℝ} {z : ℝ × ℝ} (hz : z ∈ depthTriangle 1) (d : ℝ × ℝ) :
    lineHessian (limitingCost α β γ) z d = lineHessian (normalizeCost α β γ 0) z d := by
  let line := fun r : ℝ => r • d + z
  have hEq : (fun r => limitingCost α β γ (line r)) =ᶠ[𝓝 0]
      (fun r => normalizeCost α β γ 0 (line r)) :=
    (eventually_positive_along_line (d := d) hz).mono (fun _ h => (normalizeCost_zero h.1 h.2).symm)
  exact hEq.iteratedDeriv_eq 2

/-- For fixed weights, the best capped curvature has a positive limiting coefficient. -/
theorem weighted_capped_curvature_limit {α : ℝ} :
    let readCost := fun x : ℝ × (ℝ × (ℝ × ℝ)) => transformedCost α x.1 x.2.1 x.2.2
    ∀ {β γ : ℝ}, 0 ≤ α → 0 < β → 0 ≤ γ →
      ∃ L > 0,
        IsLeast ((fun p => lineHessian (limitingCost α β γ) p.1 p.2) '' capEdgeUnitDirections) L ∧
        (∀ p ∈ cappedUnitDirections, p.1.2 < 1 →
          L < lineHessian (limitingCost α β γ) p.1 p.2) ∧
        Tendsto (fun c => c ^ 5 * sSup {m | ConvexOn ℝ (depthTriangle c)
          (fun z => readCost (β, γ, z) - m / 2 * (z.1 ^ 2 + z.2 ^ 2))}) (𝓝[>] 0) (𝓝 L) := by
  intro readCost β γ hα hβ hγ
  let L := optimalNormalizedHessian α β γ 0
  have hMin := limitHessian_isLeast_on_edge hα hβ hγ
  have hLimit := optimalPhysicalModulus_tendsto hα hβ hγ
  have hImage :
      (fun p => lineHessian (limitingCost α β γ) p.1 p.2) '' capEdgeUnitDirections =
      (fun p => lineHessian (normalizeCost α β γ 0) p.1 p.2) '' capEdgeUnitDirections := by
    apply image_congr
    exact fun p hp => limitingHessian_eq hp.1.1 p.2
  refine ⟨L, ?_, hImage ▸ hMin, ?_, hLimit⟩
  swap
  · intro p hp hp₁
    obtain ⟨q, hq, _, hStrict⟩ := limitHessian_compare_edge hα hβ hγ hp
    rw [limitingHessian_eq hp.1]
    exact (hMin.2 ⟨q, hq, rfl⟩).trans_lt (hStrict hp₁)
  obtain ⟨p, hp, hpL⟩ := hMin.1
  have hFloor := normalizedHessian_floor hα hβ hγ ⟨le_rfl, zero_le_one⟩ hp.1.1 p.2
  rw [hp.1.2] at hFloor
  have hu := hp.1.1.1
  have hgap := sub_pos.mpr hp.1.1.2.1
  exact (by positivity : 0 < 3 * β * 1 / (8 * p.1.1 ^ 2 * (p.1.2 - p.1.1))).trans_le
    (hFloor.trans_eq hpL)

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit
