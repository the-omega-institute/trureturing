import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeakGapInfimum
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source registration for finite-scale weak-gap localization. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FiniteScaleWeakGapInfimum FixedCapAnchorRadial FixedCapWeakGap WeightedCappedLimit AllPathWeakGap

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeakGapLocalization

open Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeakGapInfimum
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeakGapLocalization

private noncomputable def localizationArena : Arena where
  signature := signature
  Law model :=
    let readH := model.readout () ()
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := (30*rho^2-33*rho+36)/(1-rho)
    let D := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
    let b := leadingGap rho 1
    let F := centeredProfile A b D
    let P w := sInf (F w '' Ioi 0)
    (∃ C ≥ 0, ∃ eta > 0, ∀ {c t s : ℝ}, c ∈ Ioo 0 1 → 0 < t → s ∈ Icc 0 1 →
        |c-rho|+t < eta →
        let W := (1-rho/c)/t
        let f := fun p : (ℝ × ℝ) × (ℝ × ℝ) => readH (c,t,s,p)
        let Q := sInf (f '' cappedUnitDirections)
        0 < P W ∧
          |(Q-diagonalCurvature c (min 1 (rho/c)))/(t^2*P W)-1| ≤ C*(|c-rho|+t)) ∧
    (∃ y : ℝ → ℝ, (∀ w, 0 < y w ∧ 0 < P w ∧ F w (y w) = P w) ∧
        ∃ C ≥ 0, ∃ eta > 0, ∀ {c t s : ℝ}, c ∈ Ioo 0 1 → 0 < t → s ∈ Icc 0 1 →
        ∀ p ∈ cappedUnitDirections,
        let W := (1-rho/c)/t
        let f := fun p : (ℝ × ℝ) × (ℝ × ℝ) => readH (c,t,s,p)
        let Q := sInf (f '' cappedUnitDirections)
        let e := (f p-Q)/(t^2*P W)
        let delta := |c-rho|+t+e
        delta < eta →
        let g := (p.1.2-p.1.1)/2
        let m := (p.1.1+p.1.2)/2
        |g/(t*y W)-1|+|m-(1-t*max W (y W))|/(t*y W) ≤ C*Real.sqrt delta ∧
          (p.2.1+p.2.2)^2/(t^2*P W) ≤ C*delta)

private theorem localization_zero_rejected : ¬ localizationArena.Law zeroReadout := by
  intro law
  obtain ⟨rho,hInterval,hRoot,_,_,_⟩ := fixed_cap_anchor_radial_threshold.2.1
  have hrho : rho ∈ Ioo (0 : ℝ) 1 :=
    ⟨(by norm_num : 0 < (82224/100000 : ℝ)).trans hInterval.1,
      hInterval.2.trans (by norm_num)⟩
  obtain ⟨y,hy,C,hC,eta,hEta,h⟩ := (law hRoot).2
  let A := (30*rho^2-33*rho+36)/(1-rho)
  let D := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
  let b := leadingGap rho 1
  let P := sInf (centeredProfile A b D 0 '' Ioi 0)
  have hP : 0 < P := (hy 0).2.1
  let t := min (eta/2) (min (1/(P+1)) (1/(C+1)))
  have ht : 0 < t := lt_min (half_pos hEta) (lt_min (by positivity) (by positivity))
  have htEta : t < eta := (min_le_left _ _).trans_lt (half_lt_self hEta)
  let p : (ℝ × ℝ) × (ℝ × ℝ) := ((1/2,1),(1,0))
  have hp : p ∈ cappedUnitDirections :=
    ⟨⟨by norm_num [p],by norm_num [p],le_rfl⟩,by norm_num [p,euclideanSquare]⟩
  have hImage : (fun _ : (ℝ × ℝ) × (ℝ × ℝ) => (0 : ℝ)) '' cappedUnitDirections = {0} := by
    ext x
    constructor
    · rintro ⟨_,_,rfl⟩
      simp
    · intro hx
      exact ⟨p,hp,(Set.mem_singleton_iff.mp hx).symm⟩
  have hTest := h (c := rho) (t := t) (s := 0) hrho ht (by norm_num) p hp
  dsimp only [zeroReadout,realize] at hTest
  simp only [hImage,csInf_singleton,div_self hrho.1.ne',sub_self,div_zero,zero_div,
    abs_zero,zero_add,add_zero] at hTest
  have hBound : 1/(t^2*P) ≤ C*t := by
    simpa [p] using (hTest htEta).2
  have hCt : C*t ≤ 1 := by
    have h := (le_div_iff₀ (show 0 < C+1 by positivity)).mp
      ((min_le_right (eta/2) _).trans (min_le_right (1/(P+1)) (1/(C+1))))
    change t*(C+1) ≤ 1 at h
    nlinarith only [h,ht]
  have hPt : t*P < 1 := by
    have h := (le_div_iff₀ (show 0 < P+1 by positivity)).mp
      ((min_le_right (eta/2) _).trans (min_le_left (1/(P+1)) (1/(C+1))))
    change t*(P+1) ≤ 1 at h
    nlinarith only [h,ht]
  have htOne : t ≤ 1 := by
    have h := (le_div_iff₀ (show 0 < P+1 by positivity)).mp
      ((min_le_right (eta/2) _).trans (min_le_left (1/(P+1)) (1/(C+1))))
    change t*(P+1) ≤ 1 at h
    nlinarith only [h,mul_nonneg ht.le hP.le]
  have hSmall : t^2*P < 1 := by
    have h := mul_le_of_le_one_left (mul_nonneg ht.le hP.le) htOne
    nlinarith only [h,hPt]
  exact (not_le_of_gt hSmall)
    (by simpa using (div_le_iff₀ (mul_pos (pow_pos ht 2) hP)).mp (hBound.trans hCt))

noncomputable def localizationFamily :
    Registration localizationArena (type_of% @finite_scale_weak_gap_localization) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@finite_scale_weak_gap_localization, zeroReadout, localization_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity localizationArena.Law
    actual zeroReadout localization_zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def localizationAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finite_scale_weak_gap_localization) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeakGapLocalization.finite_scale_weak_gap_localization.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeakGapLocalization.localizationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨localizationArena⟩
  objectArena := .source ⟨localizationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source localizationArena ⟨localizationFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeakGapLocalization
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeakGapLocalization
