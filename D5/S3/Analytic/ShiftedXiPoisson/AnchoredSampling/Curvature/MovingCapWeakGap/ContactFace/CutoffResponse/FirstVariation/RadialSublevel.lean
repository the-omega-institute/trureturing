/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/RadialSublevel
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/FirstVariation/RadialSublevel
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Smooth implicit endpoints of compact radial sublevels. -/

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

set_option maxHeartbeats 3000000

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.RadialSublevel

noncomputable section

open Filter Set Real
open scoped Topology ContDiff

theorem scalar_isInvertible_of_apply_one_ne_zero {A : ℝ →L[ℝ] ℝ} (hA : A 1 ≠ 0) :
    A.IsInvertible := by
  have hValue (x : ℝ) : A x = x * A 1 := by
    simpa [smul_eq_mul] using A.map_smul x (1 : ℝ)
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := (A 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
  · apply ContinuousLinearMap.ext
    intro x
    change A ((A 1)⁻¹ * x) = x
    rw [hValue]
    field_simp
  · apply ContinuousLinearMap.ext
    intro x
    change (A 1)⁻¹ * A x = x
    rw [hValue x]
    field_simp

theorem smooth_unique_radial_root {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {F : X × ℝ → ℝ} {x₀ : X} {r₀ a b : ℝ}
    (hr : r₀ ∈ Ioo a b) (hF : ContDiffAt ℝ 1 F (x₀,r₀))
    (hRad : fderiv ℝ F (x₀,r₀) (0,1) ≠ 0)
    (hCont : ∀ r ∈ Icc a b, ContinuousAt F (x₀,r))
    (hZero : ∀ r ∈ Icc a b, F (x₀,r) = 0 ↔ r = r₀) :
    let R (x : X) := sSup {r ∈ Icc a b | F (x,r) = 0}
    R x₀ = r₀ ∧ ContDiffAt ℝ 1 R x₀ ∧
      ∀ᶠ x in 𝓝 x₀, R x ∈ Ioo a b ∧ F (x,R x) = 0 ∧
        ∀ r ∈ Icc a b, F (x,r) = 0 → r = R x := by
  intro R
  have hInv : (fderiv ℝ F (x₀,r₀) ∘L ContinuousLinearMap.inr ℝ X ℝ).IsInvertible :=
    scalar_isInvertible_of_apply_one_ne_zero hRad
  let root := hF.implicitFunction (by simp) hInv
  have hAt : root x₀ = r₀ := hF.implicitFunction_apply_self _ _
  have hRoot : ContDiffAt ℝ 1 root x₀ := hF.contDiffAt_implicitFunction _ _
  have hEq : ∀ᶠ x in 𝓝 x₀, F (x,root x) = 0 := by
    simpa only [(hZero r₀ (Ioo_subset_Icc_self hr)).mpr rfl] using
      hF.eventually_apply_implicitFunction (by simp) hInv
  have hLocal : ∀ᶠ z in 𝓝 (x₀,r₀), F z = 0 ↔ root z.1 = z.2 := by
    simpa only [(hZero r₀ (Ioo_subset_Icc_self hr)).mpr rfl] using
      hF.eventually_apply_eq_iff_implicitFunction (by simp) hInv
  change {z : X × ℝ | F z = 0 ↔ root z.1 = z.2} ∈ 𝓝 (x₀,r₀) at hLocal
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hLocal
  obtain ⟨U,hU,V,hV,hLocal⟩ := hLocal
  obtain ⟨e,he,hBall⟩ := Metric.mem_nhds_iff.mp hV
  let K := Icc a b \ Metric.ball r₀ e
  have hK : IsCompact K := isCompact_Icc.diff Metric.isOpen_ball
  have hFar : ∀ᶠ x in 𝓝 x₀, ∀ r ∈ K, F (x,r) ≠ 0 := by
    apply hK.eventually_forall_of_forall_eventually
    intro r hr'
    apply (hCont r hr'.1).eventually_ne
    intro h
    exact hr'.2 ((hZero r hr'.1).mp h ▸ Metric.mem_ball_self he)
  have hInterior : ∀ᶠ x in 𝓝 x₀, root x ∈ Ioo a b := by
    apply hRoot.continuousAt.eventually
    rw [hAt]
    exact isOpen_Ioo.mem_nhds hr
  have hUnique : ∀ᶠ x in 𝓝 x₀, root x ∈ Ioo a b ∧ F (x,root x) = 0 ∧
      ∀ r ∈ Icc a b, F (x,r) = 0 → r = root x := by
    filter_upwards [hU,hFar,hInterior,hEq] with x hx hFar hxR hxEq
    refine ⟨hxR,hxEq,?_⟩
    intro r hr' h
    have hrBall : r ∈ Metric.ball r₀ e := by
      by_contra hOut
      exact hFar r ⟨hr',hOut⟩ h
    exact ((hLocal (show (x,r) ∈ U ×ˢ V from ⟨hx,hBall hrBall⟩)).mp h).symm
  have hSame : R =ᶠ[𝓝 x₀] root := by
    filter_upwards [hUnique] with x hx
    have hSet : {r ∈ Icc a b | F (x,r) = 0} = {root x} := by
      ext r
      refine ⟨fun h => hx.2.2 r h.1 h.2,?_⟩
      rintro (rfl : r = root x)
      exact ⟨Ioo_subset_Icc_self hx.1,hx.2.1⟩
    change sSup {r ∈ Icc a b | F (x,r) = 0} = root x
    rw [hSet,csSup_singleton]
  refine ⟨hSame.self_of_nhds.trans hAt,hRoot.congr_of_eventuallyEq hSame,?_⟩
  filter_upwards [hUnique,hSame] with x hx h
  rw [h]
  exact hx


theorem smooth_radial_derivative_of_base_quadratic
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : X × ℝ → ℝ} {x₀ : X} {r a : ℝ} (hF : DifferentiableAt ℝ F (x₀,r))
    (hBase : ∀ s : ℝ, F (x₀,s) = s^2-a) :
    fderiv ℝ F (x₀,r) (0,1) = 2*r := by
  have hMap : HasFDerivAt (fun s : ℝ => (x₀,s))
      ((0 : ℝ →L[ℝ] X).prod (ContinuousLinearMap.id ℝ ℝ)) r :=
    (hasFDerivAt_const (𝕜 := ℝ) x₀ r).prodMk (hasFDerivAt_id (𝕜 := ℝ) r)
  have h := (hF.hasFDerivAt.comp r hMap).hasDerivAt
  change HasDerivAt (fun s => F (x₀,s)) (fderiv ℝ F (x₀,r) (0,1)) r at h
  rw [funext hBase] at h
  simpa using h.unique ((hasDerivAt_pow 2 r).sub_const a)

theorem smooth_compact_radial_sublevel
    {P Z : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    {F : (P × Z) × ℝ → ℝ} {p₀ : P} {K : Set Z} {a S : ℝ}
    (hK : IsCompact K) (ha : 0 < a) (hS : √a < S)
    (hF : ∀ z ∈ K, ∀ r ∈ Icc (0:ℝ) S, ContDiffAt ℝ 1 F ((p₀,z),r))
    (hBase : ∀ z ∈ K, ∀ r : ℝ, F ((p₀,z),r) = r^2-a) :
    let R (x : P × Z) := sSup {r ∈ Icc (√a/2) S | F (x,r) = 0}
    ∀ᶠ p in 𝓝 p₀, ∀ z ∈ K, R (p,z) ∈ Ioo (√a/2) S ∧
      {r | r ∈ Icc (0:ℝ) S ∧ F ((p,z),r) < 0} = Ico 0 (R (p,z)) := by
  intro R
  have hr := sqrt_pos.mpr ha
  have hL : 0 ≤ √a/2 := by positivity
  have hSq : (√a)^2 = a := sq_sqrt ha.le
  let L := √a/2
  have hLS : L ≤ S := (half_le_self hr.le).trans hS.le
  have hRad : ∀ᶠ p in 𝓝 p₀, ∀ z ∈ K, R (p,z) ∈ Ioo L S ∧ F ((p,z),R (p,z)) = 0 := by
    apply hK.eventually_forall_of_forall_eventually
    intro z hz
    have hSmooth := hF z hz (√a) ⟨hr.le,hS.le⟩
    have hSlope := smooth_radial_derivative_of_base_quadratic
      (hSmooth.differentiableAt (by simp)) (hBase z hz)
    have hZero (r : ℝ) (h : r ∈ Icc L S) : F ((p₀,z),r) = 0 ↔ r = √a := by
      rw [hBase z hz,sub_eq_zero]
      constructor
      · intro he
        have hp : (r-√a)*(r+√a) = 0 := by nlinarith only [he,hSq]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right
          (add_pos_of_nonneg_of_pos (hL.trans h.1) hr).ne')
      · rintro rfl
        exact hSq
    have hLocal := smooth_unique_radial_root (show √a ∈ Ioo L S from ⟨half_lt_self hr,hS⟩)
      hSmooth (by rw [hSlope]; positivity)
      (fun r h => (hF z hz r ⟨hL.trans h.1,h.2⟩).continuousAt) hZero
    exact hLocal.2.2.mono fun _ h => ⟨h.1,h.2.1⟩
  let reord (u : P × Z × ℝ) : (P × Z) × ℝ := ((u.1,u.2.1),u.2.2)
  have hReord : Continuous reord := by unfold reord; fun_prop
  have hBelow : ∀ᶠ p in 𝓝 p₀, ∀ z ∈ K ×ˢ Icc (0:ℝ) L, F (reord (p,z)) < 0 := by
    apply (hK.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro z hz
    have hC := (hF z.1 hz.1 z.2 ⟨hz.2.1,hz.2.2.trans hLS⟩).continuousAt
    have hC' : ContinuousAt (F ∘ reord) (p₀,z) :=
      hC.comp_of_eq (hReord.continuousAt (x := (p₀,z))) rfl
    exact (hC'.eventually_lt continuousAt_const (by
      change F ((p₀,z.1),z.2) < 0
      rw [hBase z.1 hz.1]
      have hu := pow_le_pow_left₀ hz.2.1 hz.2.2 2
      change z.2^2 ≤ (√a/2)^2 at hu
      nlinarith only [hu,hSq,ha]))
  let P' (u : P × Z × ℝ) := fderiv ℝ F (reord u) (0,1)
  have hSlope : ∀ᶠ p in 𝓝 p₀, ∀ z ∈ K ×ˢ Icc L S,
      DifferentiableAt ℝ F (reord (p,z)) ∧ 0 < P' (p,z) := by
    apply (hK.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro z hz
    have h := hF z.1 hz.1 z.2 ⟨hL.trans hz.2.1,hz.2.2⟩
    have hDiff := hReord.continuousAt (x := (p₀,z)) |>.tendsto.eventually
      ((h.eventually (by simp)).mono fun _ hs => hs.differentiableAt (by simp))
    have hc' : ContinuousAt (fderiv ℝ F ∘ reord) (p₀,z) :=
      (h.continuousAt_fderiv (by simp)).comp_of_eq (hReord.continuousAt (x := (p₀,z))) rfl
    have hc : ContinuousAt P' (p₀,z) :=
      hc'.clm_apply (continuousAt_const (y := ((0,1) : (P × Z) × ℝ)))
    have hPos : 0 < P' (p₀,z) := by
      change 0 < fderiv ℝ F ((p₀,z.1),z.2) (0,1)
      rw [smooth_radial_derivative_of_base_quadratic (h.differentiableAt (by simp)) (hBase z.1 hz.1)]
      exact mul_pos (by norm_num) ((half_pos hr).trans_le hz.2.1)
    exact hDiff.and (continuousAt_const.eventually_lt hc hPos)
  filter_upwards [hRad,hBelow,hSlope] with p hp hBelow hSlope
  intro z hz
  obtain ⟨hR,hEq⟩ := hp z hz
  refine ⟨hR,?_⟩
  let f (r : ℝ) := F ((p,z),r)
  change f (R (p,z)) = 0 at hEq
  have hDeriv (r : ℝ) (h : r ∈ Icc L S) : HasDerivAt f (P' (p,z,r)) r := by
    have hMap : HasFDerivAt (fun s : ℝ => ((p,z),s))
        ((0 : ℝ →L[ℝ] P × Z).prod (ContinuousLinearMap.id ℝ ℝ)) r :=
      (hasFDerivAt_const (𝕜 := ℝ) (p,z) r).prodMk (hasFDerivAt_id (𝕜 := ℝ) r)
    exact (((hSlope (z,r) ⟨hz,h⟩).1.hasFDerivAt).comp r hMap).hasDerivAt
  have hMono : StrictMonoOn f (Icc L S) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..)
      (fun r h => (hDeriv r h).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro r h
    rw [(hDeriv r (Ioo_subset_Icc_self h)).deriv]
    exact (hSlope (z,r) ⟨hz,Ioo_subset_Icc_self h⟩).2
  ext r
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨h₁.1,?_⟩
    by_cases hh : L ≤ r
    · apply (hMono.lt_iff_lt ⟨hh,h₁.2⟩ (Ioo_subset_Icc_self hR)).mp
      rw [hEq]
      exact h₂
    · exact (lt_of_not_ge hh).trans hR.1
  · rintro ⟨h₁,h₂⟩
    have hUpper := h₂.le.trans hR.2.le
    refine ⟨⟨h₁,hUpper⟩,?_⟩
    by_cases hh : L ≤ r
    · have h := hMono ⟨hh,hUpper⟩ (Ioo_subset_Icc_self hR) h₂
      rwa [hEq] at h
    · exact hBelow (z,r) ⟨hz, h₁,(le_of_not_ge hh)⟩

end
end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.FirstVariation.RadialSublevel
