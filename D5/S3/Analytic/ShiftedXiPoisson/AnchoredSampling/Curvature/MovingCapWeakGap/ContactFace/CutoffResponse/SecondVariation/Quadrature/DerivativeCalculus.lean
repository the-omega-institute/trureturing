/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Quadrature/DerivativeCalculus
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Second derivatives of compact integrals and normalized radial factors. -/

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.CompactIntegral

/-! Second derivatives of compact integrals and normalized radial factors. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature

noncomputable section

open Real Set Filter MeasureTheory
open scoped Topology ContDiff Interval
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.CompactIntegral
  (contDiffAt_compact_general_average_of_joint contDiffAt_two_compact_average_of_joint)

section
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {K : Set X}

private theorem second_derivative_compact_integral
    {F : ℝ × X → ℝ} {o : ℝ} (hK : IsCompact K) (hKm : MeasurableSet K)
    (hSupport : ∀ᵐ x ∂μ, x ∈ K) (hF : ∀ x ∈ K, ContDiffAt ℝ 2 F (o,x)) :
    let D (p : ℝ × X) := fderiv ℝ F p (1,0)
    iteratedDeriv 2 (fun t => ∫ x, F (t,x) ∂μ) o = ∫ x, fderiv ℝ D (o,x) (1,0) ∂μ := by
  intro D
  have hF₁ (x : X) (hx : x ∈ K) : ContDiffAt ℝ 1 F (o,x) :=
    (hF x hx).of_le (by norm_num)
  have hD (x : X) (hx : x ∈ K) : ContDiffAt ℝ 1 D (o,x) :=
    (hF x hx).fderiv_right (by norm_num) |>.clm_apply contDiffAt_const
  let i := ContinuousLinearMap.inl ℝ ℝ X
  let eval := ContinuousLinearMap.apply ℝ ℝ (1:ℝ)
  have hEval (t : ℝ) {g : ℝ × X → ℝ}
      (hInt : Integrable (fun x => (fderiv ℝ g (t,x)).comp i) μ) :
      (∫ x, (fderiv ℝ g (t,x)).comp i ∂μ) 1 =
        ∫ x, fderiv ℝ g (t,x) (1,0) ∂μ := by
    have he := eval.integral_comp_comm hInt
    exact he.symm
  have hNear (g : ℝ × X → ℝ) (hg : ∀ x ∈ K, ContDiffAt ℝ 1 g (o,x)) :
      ∀ᶠ t in 𝓝 o, Integrable (fun x => (fderiv ℝ g (t,x)).comp i) μ := by
    have hSmooth : ∀ᶠ t in 𝓝 o, ∀ x ∈ K, ContDiffAt ℝ 1 g (t,x) :=
      hK.eventually_forall_of_forall_eventually (fun x hx => (hg x hx).eventually (by norm_num))
    filter_upwards [hSmooth] with t ht
    rw [← Measure.restrict_eq_self_of_ae_mem hSupport]
    have hCont : ContinuousOn (fun x => (fderiv ℝ g (t,x)).comp i) K := by
      intro x hx
      have h := ((ht x hx).continuousAt_fderiv (by simp)).comp_of_eq
        (by fun_prop : ContinuousAt (fun y => (t,y)) x) rfl
      exact (((ContinuousLinearMap.compL ℝ ℝ (ℝ × X) ℝ).flip i).continuous.continuousAt.comp h).continuousWithinAt
    exact hCont.integrableOn_compact hK
  have hDeriv := (contDiffAt_compact_general_average_of_joint hK hKm hSupport hF₁).2
  have hDerivEq : deriv (fun t => ∫ x, F (t,x) ∂μ) =ᶠ[𝓝 o] (fun t => ∫ x, D (t,x) ∂μ) := by
    filter_upwards [hDeriv,hNear F hF₁] with t ht hInt
    rw [ht.hasDerivAt.deriv]
    exact hEval t hInt
  have hSecond := (contDiffAt_compact_general_average_of_joint hK hKm hSupport hD).2.self_of_nhds
  have hDInt := (hNear D hD).self_of_nhds
  rw [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
  rw [(hSecond.hasDerivAt.congr_of_eventuallyEq hDerivEq).deriv]
  exact hEval o hDInt


/-- Fixed opposite signs may be handled by restrictions of the same finite measure. -/
private theorem second_derivative_compact_signed_integral
    {F : ℝ × X → ℝ} {o : ℝ} (A : Set X) [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    (hK : IsCompact K) (hKm : MeasurableSet K) (hSupport : ∀ᵐ x ∂μ, x ∈ K)
    (hF : ∀ x ∈ K, ContDiffAt ℝ 2 F (o,x)) :
    let D (p : ℝ × X) := fderiv ℝ F p (1,0)
    iteratedDeriv 2 (fun t => ∫ x, (if x ∈ A then 1 else -1)*F (t,x) ∂μ) o =
      ∫ x, (if x ∈ A then 1 else -1)*fderiv ℝ D (o,x) (1,0) ∂μ := by
  intro D
  have hD (x : X) (hx : x ∈ K) : ContDiffAt ℝ 1 D (o,x) :=
    (hF x hx).fderiv_right (by norm_num) |>.clm_apply contDiffAt_const
  have hInt (g : ℝ × X → ℝ) (hg : ∀ x ∈ K, ContDiffAt ℝ 1 g (o,x)) :
      ∀ᶠ t in 𝓝 o, Integrable (fun x => g (t,x)) μ := by
    have hNear : ∀ᶠ t in 𝓝 o, ∀ x ∈ K, ContDiffAt ℝ 1 g (t,x) :=
      hK.eventually_forall_of_forall_eventually
      (fun x hx => (hg x hx).eventually (by norm_num))
    filter_upwards [hNear] with t ht
    rw [← Measure.restrict_eq_self_of_ae_mem hSupport]
    have hCont : ContinuousOn (fun x => g (t,x)) K := fun x hx =>
      ((ht x hx).continuousAt.comp_of_eq
        (by fun_prop : ContinuousAt (fun x => (t,x)) x) rfl).continuousWithinAt
    exact hCont.integrableOn_compact hK
  have hIntDeriv : Integrable (fun x => fderiv ℝ D (o,x) (1,0)) μ := by
    rw [← Measure.restrict_eq_self_of_ae_mem hSupport]
    have hCont : ContinuousOn (fun x => fderiv ℝ D (o,x) (1,0)) K := by
      intro x hx
      have hD' := (hD x hx).continuousAt_fderiv (by simp)
      have hEval := hD'.clm_apply (continuousAt_const (y := ((1,0) : ℝ × X)))
      exact (hEval.comp_of_eq (by fun_prop : ContinuousAt (fun x => (o,x)) x) rfl).continuousWithinAt
    exact hCont.integrableOn_compact hK
  have split (g : X → ℝ) (hg : Integrable g μ) :
      (∫ x, (if x ∈ A then 1 else -1)*g x ∂μ) =
        (∫ x in A, g x ∂μ) - (∫ x in Aᶜ, g x ∂μ) := by
    rw [← integral_indicator hA, ← integral_indicator hA.compl,
      ← integral_sub (hg.indicator hA) (hg.indicator hA.compl)]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ A <;> simp [hx]
  have hEq :
      (fun t => ∫ x, (if x ∈ A then 1 else -1)*F (t,x) ∂μ) =ᶠ[𝓝 o]
        (fun t => (∫ x in A, F (t,x) ∂μ)-(∫ x in Aᶜ, F (t,x) ∂μ)) :=
    (hInt F fun x hx => (hF x hx).of_le (by norm_num)).mono fun t ht => split _ ht
  have hL := contDiffAt_two_compact_average_of_joint (μ := μ.restrict A) hK hKm
    (ae_mono Measure.restrict_le_self hSupport) hF
  have hR := contDiffAt_two_compact_average_of_joint (μ := μ.restrict Aᶜ) hK hKm
    (ae_mono Measure.restrict_le_self hSupport) hF
  have hLeft := second_derivative_compact_integral (μ := μ.restrict A) hK hKm
    (ae_mono Measure.restrict_le_self hSupport) hF
  have hRight := second_derivative_compact_integral (μ := μ.restrict Aᶜ) hK hKm
    (ae_mono Measure.restrict_le_self hSupport) hF
  calc
    _ = iteratedDeriv 2 ((fun t => ∫ x in A, F (t,x) ∂μ) -
        (fun t => ∫ x in Aᶜ, F (t,x) ∂μ)) o := hEq.iteratedDeriv_eq 2
    _ = iteratedDeriv 2 (fun t => ∫ x in A, F (t,x) ∂μ) o -
        iteratedDeriv 2 (fun t => ∫ x in Aᶜ, F (t,x) ∂μ) o :=
      iteratedDeriv_sub hL hR
    _ = _ := by rw [hLeft,hRight,split _ hIntDeriv]


theorem second_slice_derivative
    {g : ℝ × X → ℝ} {o : ℝ} {z : X} (hg : ContDiffAt ℝ 2 g (o,z)) :
    let T (p : ℝ × X) := fderiv ℝ g p (1,0)
    iteratedDeriv 2 (fun t => g (t,z)) o = fderiv ℝ T (o,z) (1,0) := by
  intro T
  let p (t : ℝ) := (t,z)
  have hp : Tendsto p (𝓝 o) (𝓝 (o,z)) := (by fun_prop : ContinuousAt p o).tendsto
  have hDiff : ∀ᶠ q in 𝓝 (o,z), DifferentiableAt ℝ g q :=
    (hg.eventually (by norm_num)).mono fun _ h => h.differentiableAt (by norm_num)
  have hEq : deriv (g ∘ p) =ᶠ[𝓝 o] T ∘ p := by
    filter_upwards [hp.eventually hDiff] with t h
    have hp' : HasDerivAt p (1,0) t := (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
    exact (h.hasFDerivAt.comp_hasDerivAt t hp').deriv
  have hT : ContDiffAt ℝ 1 T (o,z) :=
    (hg.fderiv_right (by norm_num)).clm_apply contDiffAt_const
  have hp' : HasDerivAt p (1,0) o := (hasDerivAt_id o).prodMk (hasDerivAt_const o z)
  have ht := hT.differentiableAt_one.hasFDerivAt.comp_hasDerivAt o hp'
  rw [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one]
  change deriv (deriv (g ∘ p)) o = _
  exact (ht.congr_of_eventuallyEq hEq).deriv

theorem second_derivative_compact_signed_integral_slices
    {F : ℝ × X → ℝ} {o : ℝ} (A : Set X) [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    (hK : IsCompact K) (hKm : MeasurableSet K) (hSupport : ∀ᵐ x ∂μ, x ∈ K)
    (hF : ∀ x ∈ K, ContDiffAt ℝ 2 F (o,x)) :
    iteratedDeriv 2 (fun t => ∫ x, (if x ∈ A then 1 else -1)*F (t,x) ∂μ) o =
      ∫ x, (if x ∈ A then 1 else -1)*iteratedDeriv 2 (fun t => F (t,x)) o ∂μ := by
  rw [second_derivative_compact_signed_integral A hA hK hKm hSupport hF]
  apply integral_congr_ae
  filter_upwards [hSupport] with x hx
  rw [second_slice_derivative (hF x hx)]



end

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem translated_ray_second_derivative {g : E → ℝ} {q : ℝ → E} {d : ℝ → ℝ}
    (hg : ContDiffAt ℝ 2 g (q 0)) (hq : ContDiffAt ℝ 2 q 0)
    (hd : ContDiffAt ℝ 2 d 0) (hd₀ : d 0 = 0) (v : E) :
    let v₁ := deriv q 0 + deriv d 0 • v
    let v₂ := iteratedDeriv 2 q 0 + iteratedDeriv 2 d 0 • v
    iteratedDeriv 2 (fun t => g (q t+d t • v)) 0 =
      fderiv ℝ (fderiv ℝ g) (q 0) v₁ v₁ + fderiv ℝ g (q 0) v₂ := by
  intro v₁ v₂
  let r (t : ℝ) := q t + d t • v
  have hr₀ : r 0 = q 0 := by simp [r,hd₀]
  have hr : ContDiffAt ℝ 2 r 0 := hq.add (hd.smul contDiffAt_const)
  have h₁ : deriv r 0 = v₁ := by
    exact (((hq.differentiableAt (by norm_num)).hasDerivAt).add
      (((hd.differentiableAt (by norm_num)).hasDerivAt).smul_const v)).deriv
  have h₂ : iteratedDeriv 2 r 0 = v₂ := by
    unfold r
    have hcv : ContDiffAt ℝ 2 (fun t => d t • v) 0 := hd.smul contDiffAt_const
    have hv : iteratedDeriv 2 (fun t => d t • v) 0 = iteratedDeriv 2 d 0 • v :=
      iteratedDeriv_smul_const hd v
    rw [iteratedDeriv_fun_add hq hcv, hv]
  change iteratedDeriv 2 (g ∘ r) 0 = _
  rw [iteratedDeriv_vcomp_two (hr₀.symm ▸ hg) hr, iteratedFDeriv_two_apply,
    hr₀, h₁, h₂]


end

private theorem integral_linear_weight_quadratic (w₀ w₁ a b c : ℝ) :
    (∫ s in (0:ℝ)..1, (w₀+w₁*s)*(a+b*s+c*s^2)) =
      (w₀+w₁/2)*a+(w₀/2+w₁/3)*b+(w₀/3+w₁/4)*c := by
  have hRing : (fun s : ℝ => (w₀+w₁*s)*(a+b*s+c*s^2)) =
      fun s => (w₀*a) + (w₀*b+w₁*a)*s^1 + (w₀*c+w₁*b)*s^2 + (w₁*c)*s^3 := by
    funext s
    ring
  rw [hRing]
  repeat' rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const]
  norm_num
  ring

theorem translated_ray_weighted_average_second_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {q : ℝ → E} {d : ℝ → ℝ}
    (hg : ContDiffAt ℝ 2 g (q 0)) (hq : ContDiffAt ℝ 2 q 0)
    (hd : ContDiffAt ℝ 2 d 0) (hd₀ : d 0 = 0) (v : E) (w₀ w₁ : ℝ) :
    let B := fderiv ℝ (fderiv ℝ g) (q 0)
    let A := fderiv ℝ g (q 0)
    let x := deriv q 0
    let y := iteratedDeriv 2 q 0
    let x' := deriv d 0 • v
    let y' := iteratedDeriv 2 d 0 • v
    iteratedDeriv 2 (fun t => ∫ s in (0:ℝ)..1, (w₀+w₁*s)*g (q t+(s*d t) • v)) 0 =
      (w₀+w₁/2)*(B x x+A y)+(w₀/2+w₁/3)*(B x x'+B x' x+A y')+(w₀/3+w₁/4)*B x' x' := by
  intro B A x y x' y'
  let μ : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)
  let F (p : ℝ × ℝ) := (w₀+w₁*p.2)*g (q p.1+(p.2*d p.1) • v)
  have hSupport : ∀ᵐ s ∂μ, s ∈ Icc 0 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs => Ioc_subset_Icc_self hs
  have hF (s : ℝ) (_ : s ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ 2 F (0,s) := by
    let path (p : ℝ × ℝ) := q p.1+(p.2*d p.1) • v
    have hBase : path (0,s) = q 0 := by simp [path,hd₀]
    have hPath : ContDiffAt ℝ 2 path (0,s) :=
      (hq.comp (0,s) contDiffAt_fst).add
        ((contDiffAt_snd.mul (hd.comp (0,s) contDiffAt_fst)).smul contDiffAt_const)
    have hW : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => w₀+w₁*p.2) (0,s) := by fun_prop
    exact hW.mul ((hBase.symm ▸ hg).comp (0,s) hPath)
  simp only [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num)]
  change iteratedDeriv 2 (fun t => ∫ s, F (t,s) ∂μ) 0 = _
  rw [second_derivative_compact_integral isCompact_Icc measurableSet_Icc hSupport hF]
  let a := B x x+A y
  let b := B x x'+B x' x+A y'
  let c := B x' x'
  have hInt : (∫ s, fderiv ℝ (fun p : ℝ × ℝ => fderiv ℝ F p (1,0))
        (0,s) (1,0) ∂μ) = ∫ s, (w₀+w₁*s)*(a+b*s+c*s^2) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hSupport] with s hs
    rw [← second_slice_derivative (hF s hs)]
    let ds (t : ℝ) := s*d t
    have hds : ContDiffAt ℝ 2 ds 0 := contDiffAt_const.mul hd
    have hds₀ : ds 0 = 0 := by simp [ds,hd₀]
    let path (t : ℝ) := q t+ds t • v
    have hPath : ContDiffAt ℝ 2 path 0 := hq.add (hds.smul contDiffAt_const)
    have hBase : path 0 = q 0 := by simp [path,hds₀]
    have hG : ContDiffAt ℝ 2 (fun t => g (path t)) 0 :=
      (hBase.symm ▸ hg).comp 0 hPath
    change iteratedDeriv 2 (fun t => (w₀+w₁*s)*g (path t)) 0 = _
    rw [iteratedDeriv_const_mul _ hG]
    change _ * iteratedDeriv 2 (fun t => g (q t+ds t • v)) 0 = _
    rw [translated_ray_second_derivative hg hq hds hds₀]
    have hOne : deriv ds 0 = s*deriv d 0 := by simp [ds,deriv_const_mul]
    have hTwo : iteratedDeriv 2 ds 0 = s*iteratedDeriv 2 d 0 := iteratedDeriv_const_mul s hd
    change (w₀+w₁*s)*(B (x+deriv ds 0 • v) (x+deriv ds 0 • v)+A (y+iteratedDeriv 2 ds 0 • v)) = _
    rw [hOne,hTwo,← smul_smul,← smul_smul]
    change (w₀+w₁*s)*(B (x+s • x') (x+s • x')+A (y+s • y')) = _
    simp only [a,b,c,map_add,map_smul,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  rw [hInt]
  change (∫ s in Ioc (0:ℝ) 1, (w₀+w₁*s)*(a+b*s+c*s^2)) = _
  rw [← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num)]
  exact integral_linear_weight_quadratic w₀ w₁ a b c


theorem translated_ray_weighted_average_first_derivative
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {q : ℝ → E} {d : ℝ → ℝ}
    (hg : ContDiffAt ℝ 1 g (q 0)) (hq : ContDiffAt ℝ 1 q 0)
    (hd : ContDiffAt ℝ 1 d 0) (hd₀ : d 0 = 0) (v : E) (w₀ w₁ : ℝ) :
    let A := fderiv ℝ g (q 0)
    deriv (fun t => ∫ s in (0:ℝ)..1, (w₀+w₁*s)*g (q t+(s*d t) • v)) 0 =
      (w₀+w₁/2)*A (deriv q 0)+(w₀/2+w₁/3)*A (deriv d 0 • v) := by
  intro A
  let μ : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)
  let F (p : ℝ × ℝ) := (w₀+w₁*p.2)*g (q p.1+(p.2*d p.1) • v)
  have hSupport : ∀ᵐ s ∂μ, s ∈ Icc 0 1 :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs => Ioc_subset_Icc_self hs
  have hF (s : ℝ) (_ : s ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ 1 F (0,s) := by
    let path (p : ℝ × ℝ) := q p.1+(p.2*d p.1) • v
    have hBase : path (0,s) = q 0 := by simp [path,hd₀]
    have hPath : ContDiffAt ℝ 1 path (0,s) :=
      (hq.comp (0,s) contDiffAt_fst).add
        ((contDiffAt_snd.mul (hd.comp (0,s) contDiffAt_fst)).smul contDiffAt_const)
    have hW : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => w₀+w₁*p.2) (0,s) := by fun_prop
    exact hW.mul ((hBase.symm ▸ hg).comp (0,s) hPath)
  let i := ContinuousLinearMap.inl ℝ ℝ ℝ
  let EVAL := ContinuousLinearMap.apply ℝ ℝ (1:ℝ)
  have hInt : Integrable (fun s => (fderiv ℝ F (0,s)).comp i) μ := by
    rw [← Measure.restrict_eq_self_of_ae_mem hSupport]
    have hCont : ContinuousOn (fun s => (fderiv ℝ F (0,s)).comp i) (Icc 0 1) := by
      intro s hs
      have h := ((hF s hs).continuousAt_fderiv (by simp)).comp_of_eq
        (by fun_prop : ContinuousAt (fun s : ℝ => ((0:ℝ),s)) s) rfl
      exact (((ContinuousLinearMap.compL ℝ ℝ (ℝ × ℝ) ℝ).flip i).continuous.continuousAt.comp h).continuousWithinAt
    exact hCont.integrableOn_compact isCompact_Icc
  have hDeriv := (contDiffAt_compact_general_average_of_joint isCompact_Icc measurableSet_Icc hSupport hF).2.self_of_nhds
  simp only [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num)]
  change deriv (fun t => ∫ s, F (t,s) ∂μ) 0 = _
  rw [hDeriv.hasDerivAt.deriv]
  change EVAL (∫ s, (fderiv ℝ F (0,s)).comp i ∂μ) = _
  rw [← EVAL.integral_comp_comm hInt]
  let a := A (deriv q 0)
  let b := A (deriv d 0 • v)
  have hPoint : (∫ s, EVAL ((fderiv ℝ F (0,s)).comp i) ∂μ) =
      ∫ s, (w₀+w₁*s)*(a+b*s+0*s^2) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hSupport] with s hs
    let path (t : ℝ) := q t+(s*d t) • v
    have hp₀ : path 0 = q 0 := by simp [path,hd₀]
    have hpath : HasDerivAt path (deriv q 0 + (s*deriv d 0) • v) 0 :=
      hq.differentiableAt_one.hasDerivAt.add
        ((hd.differentiableAt_one.hasDerivAt.const_mul s).smul_const v)
    have h1 := ((hp₀.symm ▸ hg).differentiableAt_one.hasFDerivAt.comp_hasDerivAt 0 hpath).const_mul
      (w₀+w₁*s)
    have h2 := (hF s hs).differentiableAt_one.hasFDerivAt.comp_hasDerivAt 0
      ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const 0 s))
    change fderiv ℝ F (0,s) (1,0) = _
    rw [← h2.deriv]
    change deriv (fun t => (w₀+w₁*s)*g (path t)) 0 = _
    rw [show deriv (fun t => (w₀+w₁*s)*g (path t)) 0 = _ from h1.deriv]
    change (w₀+w₁*s)*fderiv ℝ g (path 0) (deriv q 0 + (s*deriv d 0) • v) = _
    rw [hp₀,← smul_smul]
    simp only [a,b,A,map_add,map_smul,smul_eq_mul]
    ring
  rw [hPoint]
  change (∫ s in Ioc (0:ℝ) 1, (w₀+w₁*s)*(a+b*s+0*s^2)) = _
  rw [← intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num),
    integral_linear_weight_quadratic]
  simp [a,b]


theorem translated_ray_weighted_average_second_derivative_simpson
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : E → ℝ} {q : ℝ → E} {d : ℝ → ℝ}
    (hg : ContDiffAt ℝ 2 g (q 0)) (hq : ContDiffAt ℝ 2 q 0)
    (hd : ContDiffAt ℝ 2 d 0) (hd₀ : d 0 = 0) (v : E) (w₀ w₁ : ℝ) :
    let F (s t : ℝ) := (w₀+w₁*s)*g (q t+(s*d t) • v)
    iteratedDeriv 2 (fun t => ∫ s in (0:ℝ)..1, F s t) 0 =
      (iteratedDeriv 2 (F 0) 0 + 4*iteratedDeriv 2 (F (1/2)) 0 +
        iteratedDeriv 2 (F 1) 0)/6 := by
  intro F
  let A := fderiv ℝ g (q 0)
  let B := fderiv ℝ (fderiv ℝ g) (q 0)
  let x := deriv q 0
  let y := iteratedDeriv 2 q 0
  let x' := deriv d 0 • v
  let y' := iteratedDeriv 2 d 0 • v
  let a := B x x+A y
  let b := B x x'+B x' x+A y'
  let c := B x' x'
  have hPoint (s : ℝ) : iteratedDeriv 2 (F s) 0 = (w₀+w₁*s)*(a+b*s+c*s^2) := by
    let ds (t : ℝ) := s*d t
    have hds : ContDiffAt ℝ 2 ds 0 := contDiffAt_const.mul hd
    have hds₀ : ds 0 = 0 := by simp [ds,hd₀]
    let path (t : ℝ) := q t+ds t • v
    have hPath : ContDiffAt ℝ 2 path 0 := hq.add (hds.smul contDiffAt_const)
    have hBase : path 0 = q 0 := by simp [path,hds₀]
    have hG : ContDiffAt ℝ 2 (fun t => g (path t)) 0 :=
      (hBase.symm ▸ hg).comp 0 hPath
    change iteratedDeriv 2 (fun t => (w₀+w₁*s)*g (path t)) 0 = _
    rw [iteratedDeriv_const_mul _ hG]
    change _ * iteratedDeriv 2 (fun t => g (q t+ds t • v)) 0 = _
    rw [translated_ray_second_derivative hg hq hds hds₀]
    have hOne : deriv ds 0 = s*deriv d 0 := by simp [ds]
    have hTwo : iteratedDeriv 2 ds 0 = s*iteratedDeriv 2 d 0 := iteratedDeriv_const_mul s hd
    change (w₀+w₁*s)*(B (x+deriv ds 0 • v) (x+deriv ds 0 • v)+A (y+iteratedDeriv 2 ds 0 • v)) = _
    rw [hOne,hTwo,← smul_smul,← smul_smul]
    change (w₀+w₁*s)*(B (x+s • x') (x+s • x')+A (y+s • y')) = _
    simp only [a,b,c,map_add,map_smul,ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply,smul_eq_mul]
    ring
  change iteratedDeriv 2 (fun t => ∫ s in (0:ℝ)..1, (w₀+w₁*s)*g (q t+(s*d t) • v)) 0 = _
  rw [translated_ray_weighted_average_second_derivative hg hq hd hd₀ v w₀ w₁]
  rw [hPoint 0,hPoint (1/2),hPoint 1]
  change (w₀+w₁/2)*a+(w₀/2+w₁/3)*b+(w₀/3+w₁/4)*c = _
  ring


theorem second_derivative_div_at_zero {f g : ℝ → ℝ}
    (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0) (hg₀ : g 0 ≠ 0) :
    iteratedDeriv 2 (fun t => f t / g t) 0 =
      iteratedDeriv 2 f 0 / g 0 - 2 * deriv f 0 * deriv g 0 / (g 0)^2 -
      f 0 * iteratedDeriv 2 g 0 / (g 0)^2 + 2 * f 0 * (deriv g 0)^2 / (g 0)^3 := by
  let q (t : ℝ) := f t/g t
  have hq : ContDiffAt ℝ 2 q 0 := hf.div hg hg₀
  have hq' : deriv q 0 = (deriv f 0*g 0-f 0*deriv g 0)/(g 0)^2 :=
    (((hf.differentiableAt (by norm_num)).hasDerivAt).div
      ((hg.differentiableAt (by norm_num)).hasDerivAt) hg₀).deriv
  have hEq : (fun t => q t*g t) =ᶠ[𝓝 0] f := by
    filter_upwards [(hg.continuousAt.tendsto.eventually_ne hg₀)] with t ht
    exact div_mul_cancel₀ (f t) ht
  have hP := hEq.iteratedDeriv_eq 2
  rw [iteratedDeriv_fun_mul hq hg, Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_one] at hP
  norm_num [iteratedDeriv_zero,iteratedDeriv_one] at hP
  change iteratedDeriv 2 q 0 = _
  rw [← hP,hq']
  dsimp only [q]
  field_simp [hg₀]
  <;> ring


private theorem second_derivative_time_power_mul {f : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0)
    (n : ℕ) (hn : 2 ≤ n) :
    iteratedDeriv 2 (fun t => t^n*f t) 0 = if n = 2 then 2*f 0 else 0 := by
  have hPow : ContDiffAt ℝ 2 (fun t : ℝ => t^n) 0 := contDiffAt_id.pow n
  rw [iteratedDeriv_fun_mul hPow hf]
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one]
  simp only [iteratedDeriv_fun_pow_zero]
  have hn₀ : n ≠ 0 := by omega
  have hn₁ : n ≠ 1 := by omega
  by_cases h : n = 2
  · subst n
    norm_num [iteratedDeriv_zero]
  · have hn₂ : 2 ≠ n := Ne.symm h
    norm_num [Ne.symm hn₀,Ne.symm hn₁,hn₂,h,iteratedDeriv_zero]

private theorem polar_cutoff_quadratic_time_correction {G d c E b : ℝ → ℝ}
    (hG : ContDiffAt ℝ 2 G 0) (hG₀ : 0 < G 0) (hd : ContDiffAt ℝ 2 d 0)
    (hc : ContDiffAt ℝ 2 c 0) (hE : ContDiffAt ℝ 2 E 0) (hb : ContDiffAt ℝ 2 b 0)
    (beta : ℝ) :
    let U (t : ℝ) := √((G t)^2+4*t^4*(d t)^2*(c t)^2)
    let F (t : ℝ) := E t-t^2*(2*(c t)^2/(U t+G t))*(1-beta^2)-b t
    iteratedDeriv 2 F 0 =
      iteratedDeriv 2 E 0 - iteratedDeriv 2 b 0 - (2*(c 0)^2/(G 0))*(1-beta^2) := by
  intro U F
  have hU₀ : U 0 = G 0 := by simp [U,sqrt_sq hG₀.le]
  have hArg : G 0 ^ 2 + 4 * (0:ℝ)^4*d 0^2*c 0^2 ≠ 0 := by
    simp [hG₀.ne']
  have hSmooth : ContDiffAt ℝ 2 U 0 := by
    dsimp only [U]
    have hTerm : ContDiffAt ℝ 2 (fun t : ℝ => 4*t^4*d t^2*c t^2) 0 :=
      ((contDiffAt_const.mul (contDiffAt_id.pow 4)).mul (hd.pow 2)).mul (hc.pow 2)
    exact ((hG.pow 2).add hTerm).sqrt hArg
  let f (t : ℝ) := (2*(c t)^2/(U t+G t))*(1-beta^2)
  have hf : ContDiffAt ℝ 2 f 0 := by
    have hPos : 0 < U 0+G 0 := by rw [hU₀]; positivity
    exact ((contDiffAt_const.mul (hc.pow 2)).div (hSmooth.add hG) hPos.ne').mul contDiffAt_const
  have hFactor : F = fun t => E t-t^2*f t-b t := by
    funext t
    dsimp [F,f]
    ring
  have hPow : ContDiffAt ℝ 2 (fun t => t^2*f t) 0 := (contDiffAt_id.pow 2).mul hf
  rw [hFactor,iteratedDeriv_fun_sub (hE.sub hPow) hb,
    iteratedDeriv_fun_sub hE hPow,
    second_derivative_time_power_mul hf 2 (by decide)]
  simp only [ite_true,f,hU₀]
  field_simp [hG₀.ne']
  <;> ring


theorem polar_cutoff_time_slices {G d c E b : ℝ → ℝ}
    (hG : ContDiffAt ℝ 2 G 0) (hG₀ : 0 < G 0) (hd : ContDiffAt ℝ 2 d 0)
    (hc : ContDiffAt ℝ 2 c 0) (hE : ContDiffAt ℝ 2 E 0) (hb : ContDiffAt ℝ 2 b 0)
    (beta : ℝ) :
    let U (t : ℝ) := √((G t)^2+4*t^4*(d t)^2*(c t)^2)
    let F (t : ℝ) := E t-t^2*(2*(c t)^2/(U t+G t))*(1-beta^2)-b t
    deriv F 0 = deriv E 0 - deriv b 0 ∧
    iteratedDeriv 2 F 0 =
      iteratedDeriv 2 E 0 - iteratedDeriv 2 b 0 - (2*(c 0)^2/G 0)*(1-beta^2) := by
  intro U F
  refine ⟨?_, polar_cutoff_quadratic_time_correction hG hG₀ hd hc hE hb beta⟩
  have hU₀ : U 0 = G 0 := by simp [U,sqrt_sq hG₀.le]
  have hU : ContDiffAt ℝ 2 U 0 := by
    dsimp only [U]
    have hTerm : ContDiffAt ℝ 2 (fun t : ℝ => 4*t^4*d t^2*c t^2) 0 :=
      ((contDiffAt_const.mul (contDiffAt_id.pow 4)).mul (hd.pow 2)).mul (hc.pow 2)
    exact ((hG.pow 2).add hTerm).sqrt (by simp [hG₀.ne'])
  let K (t : ℝ) := (2*(c t)^2/(U t+G t))*(1-beta^2)
  have hNZ : U 0+G 0 ≠ 0 := by rw [hU₀]; positivity
  have hK : ContDiffAt ℝ 2 K 0 :=
    ((contDiffAt_const.mul (hc.pow 2)).div (hU.add hG) hNZ).mul contDiffAt_const
  have ht : HasDerivAt (fun t : ℝ => t^2) 0 0 := by
    simpa only [show id^(2:ℕ) = (fun t : ℝ => t^2) by rfl, id_eq, Nat.cast_ofNat,
      zero_pow (by decide : (1:ℕ) ≠ 0), mul_zero, zero_mul, mul_one]
      using (hasDerivAt_id (0:ℝ)).pow 2
  have hTK : HasDerivAt (fun t : ℝ => t^2*K t) 0 0 := by
    change HasDerivAt ((fun t : ℝ => t^2)*K) 0 0
    simpa using ht.mul (hK.differentiableAt (by norm_num)).hasDerivAt
  have hF' : F = fun t => E t-t^2*K t-b t := by
    funext t
    dsimp [F,K]
    ring
  rw [hF']
  change deriv (E-(fun t : ℝ => t^2*K t)-b) 0 = _
  simpa using (((hE.differentiableAt (by norm_num)).hasDerivAt.sub hTK).sub
    (hb.differentiableAt (by norm_num)).hasDerivAt).deriv


theorem polar_radical_preserves_quadratic_jet {g d c : ℝ → ℝ}
    (hPos : 0 < g 0) (hg : ContDiffAt ℝ 2 g 0) (hd : ContDiffAt ℝ 2 d 0)
    (hc : ContDiffAt ℝ 2 c 0) :
    let U (t : ℝ) := √(g t^2+4*t^4*d t^2*c t^2)
    U 0 = g 0 ∧ deriv U 0 = deriv g 0 ∧ iteratedDeriv 2 U 0 = iteratedDeriv 2 g 0 := by
  intro U
  let T (t : ℝ) := 4*d t^2*c t^2
  let S (t : ℝ) := t^4*T t
  have hEq : (fun t => U t*U t) = fun t => g t*g t+S t := by
    funext t
    have h := sq_sqrt (show 0 ≤ g t^2+4*t^4*d t^2*c t^2 by positivity)
    change U t^2 = _ at h
    rw [← pow_two,h]
    dsimp only [S,T]
    ring
  have hT : ContDiffAt ℝ 2 T 0 := (contDiffAt_const.mul (hd.pow 2)).mul (hc.pow 2)
  have hPower : ContDiffAt ℝ 2 (fun t : ℝ => t^4) 0 := contDiffAt_id.pow 4
  have hS : ContDiffAt ℝ 2 S 0 := hPower.mul hT
  have hSmooth : ContDiffAt ℝ 2 U 0 := by
    have hArg : (fun t => g t^2+4*t^4*d t^2*c t^2) = fun t => g t^2+S t := by
      funext t
      dsimp only [S,T]
      ring
    have hpositive : (fun t => g t^2+S t) 0 ≠ 0 := by simp [S,hPos.ne']
    have hU : U = fun t => √(g t^2+S t) := by
      funext t
      exact congrArg Real.sqrt (congrFun hArg t)
    rw [hU]
    exact ((hg.pow 2).add hS).sqrt hpositive
  have h₀ : U 0 = g 0 := by simp [U,sqrt_sq hPos.le]
  have hPower₁ : deriv (fun t : ℝ => t^4) 0 = 0 := by
    have h := ((hasDerivAt_id (0:ℝ)).pow 4).deriv
    simpa [Pi.pow_def] using h
  have hS₁ : deriv S 0 = 0 := by
    dsimp only [S]
    rw [deriv_fun_mul (hPower.differentiableAt (by norm_num)) (hT.differentiableAt (by norm_num)),
      hPower₁]
    norm_num
  have hS₂ : iteratedDeriv 2 S 0 = 0 := by
    dsimp only [S]
    rw [iteratedDeriv_fun_mul hPower hT,Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one]
    norm_num [iteratedDeriv_zero,iteratedDeriv_one,hPower₁,iteratedDeriv_pow]
  have h₁ : deriv U 0 = deriv g 0 := by
    have h := congrArg (fun f : ℝ → ℝ => deriv f 0) hEq
    change deriv (fun t => U t*U t) 0 = deriv (fun t => g t*g t+S t) 0 at h
    rw [deriv_fun_mul (hSmooth.differentiableAt (by norm_num)) (hSmooth.differentiableAt (by norm_num)),
      deriv_fun_add ((hg.mul hg).differentiableAt (by norm_num)) (hS.differentiableAt (by norm_num)),
      deriv_fun_mul (hg.differentiableAt (by norm_num)) (hg.differentiableAt (by norm_num)),h₀,hS₁] at h
    have hz : (deriv U 0-deriv g 0)*g 0 = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hPos.ne')
  refine ⟨h₀,h₁,?_⟩
  have h := congrArg (fun f : ℝ → ℝ => iteratedDeriv 2 f 0) hEq
  change iteratedDeriv 2 (fun t => U t*U t) 0 = iteratedDeriv 2 (fun t => g t*g t+S t) 0 at h
  rw [iteratedDeriv_fun_add (hg.mul hg) hS, hS₂,
    iteratedDeriv_fun_mul hSmooth hSmooth,iteratedDeriv_fun_mul hg hg] at h
  norm_num [Finset.sum_range_succ,iteratedDeriv_zero,iteratedDeriv_one,h₀,h₁] at h
  have hz : (iteratedDeriv 2 U 0-iteratedDeriv 2 g 0)*g 0 = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hPos.ne')


theorem partial_deriv_time {F : ℝ × ℝ → ℝ} {t r : ℝ}
    (hF : DifferentiableAt ℝ F (t,r)) :
    deriv (fun s => F (s,r)) t = fderiv ℝ F (t,r) (1,0) := by
  have hp : HasDerivAt (fun s : ℝ => (s,r)) (1,0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t r)
  exact (hF.hasFDerivAt.comp_hasDerivAt_of_eq t hp rfl).deriv

theorem polar_coordinate_hessian_slices {F : ℝ × ℝ → ℝ} {r : ℝ}
    (hF : ContDiffAt ℝ 2 F (0,r)) :
    let H := fderiv ℝ (fderiv ℝ F) (0,r)
    iteratedDeriv 2 (fun t => F (t,r)) 0 = H (1,0) (1,0) ∧
    deriv (fun s => deriv (fun t => F (t,s)) 0) r = H (0,1) (1,0) ∧
    deriv (fun s => F (0,s)) r = fderiv ℝ F (0,r) (0,1) ∧
    iteratedDeriv 2 (fun s => F (0,s)) r = H (0,1) (0,1) := by
  intro H
  let L := fderiv ℝ F
  have hL : DifferentiableAt ℝ L (0,r) :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  let P (p : ℝ × ℝ) := L p (1,0)
  let Q (p : ℝ × ℝ) := L p (0,1)
  let timeMap := ContinuousLinearMap.apply ℝ ℝ ((1,0) : ℝ × ℝ)
  let radiusMap := ContinuousLinearMap.apply ℝ ℝ ((0,1) : ℝ × ℝ)
  have hP : HasFDerivAt P (timeMap.comp H) (0,r) := timeMap.hasFDerivAt.comp (0,r) hL.hasFDerivAt
  have hQ : HasFDerivAt Q (radiusMap.comp H) (0,r) := radiusMap.hasFDerivAt.comp (0,r) hL.hasFDerivAt
  let T (t : ℝ) := (t,r)
  let R (s : ℝ) := ((0:ℝ),s)
  have hT : HasDerivAt T (1,0) 0 := (hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) r)
  have hR : HasDerivAt R (0,1) r := (hasDerivAt_const r (0:ℝ)).prodMk (hasDerivAt_id r)
  have hNear : ∀ᶠ p in 𝓝 (0,r), DifferentiableAt ℝ F p :=
    ((hF.of_le (m := 1) (by norm_num)).eventually (by simp)).mono
      fun _ hp => hp.differentiableAt_one
  have hTNear := hT.continuousAt.tendsto.eventually hNear
  have hRNear := hR.continuousAt.tendsto.eventually hNear
  have htt : deriv (fun t => F (t,r)) =ᶠ[𝓝 (0:ℝ)] P ∘ T :=
    hTNear.mono fun _ h => partial_deriv_time h
  have htr : (fun s => deriv (fun t => F (t,s)) 0) =ᶠ[𝓝 r] P ∘ R :=
    hRNear.mono fun _ h => partial_deriv_time h
  have hrr : deriv (fun s => F (0,s)) =ᶠ[𝓝 r] Q ∘ R := by
    filter_upwards [hRNear] with s hs
    have hdr : HasDerivAt R (0,1) s := (hasDerivAt_const s (0:ℝ)).prodMk (hasDerivAt_id s)
    exact (hs.hasFDerivAt.comp_hasDerivAt_of_eq s hdr rfl).deriv
  refine ⟨?_,?_,hrr.eq_of_nhds,?_⟩
  · rw [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,htt.deriv_eq]
    exact (hP.comp_hasDerivAt_of_eq 0 hT rfl).deriv
  · rw [htr.deriv_eq]
    exact (hP.comp_hasDerivAt_of_eq r hR rfl).deriv
  · rw [show (2:ℕ) = 1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,hrr.deriv_eq]
    exact (hQ.comp_hasDerivAt_of_eq r hR rfl).deriv

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature
