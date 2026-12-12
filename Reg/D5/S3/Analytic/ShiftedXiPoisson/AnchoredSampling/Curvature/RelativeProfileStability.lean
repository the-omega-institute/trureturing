import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.RelativeProfileStability
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Registration of the profile readout in the relative stability bound. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open RelativeProfileStability AllPathWeakGap

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.RelativeProfileStability

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => ℝ × ℝ × ℝ × ℝ × ℝ) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ input =>
    let (A,b,D,w,y) := input
    centeredProfile A b D w y) (fun e => nomatch e)

private noncomputable def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let readProfile := model.readout () ()
    ∀ {A b D : ℝ}, 0 < A → 0 < b → 0 < D →
    let F (w y : ℝ) := readProfile (A,b,D,w,y)
    let P (w : ℝ) := sInf (F w '' Ioi 0)
    ∃ z : ℝ → ℝ,
      (∀ w, 0 < z w ∧ 0 < P w ∧ F w (z w) = P w ∧
        ∀ y > 0, let r := y / z w
          let e := (F w y - P w) / P w
          (1 / r ^ 3 + 3 * r - 4) / 4 ≤ e ∧ (r - 1) ^ 2 ≤ (16 / 9) * e * (1 + e)) ∧
      ∀ r > 0, Tendsto (fun w => (F w (r * z w) - P w) / P w)
        atBot (𝓝 ((1 / r ^ 3 + 3 * r - 4) / 4))

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro law
  obtain ⟨z,hz,_⟩ := law (A := 1) (b := 1) (D := 1) zero_lt_one zero_lt_one zero_lt_one
  have hImage : (fun _ : ℝ => (0 : ℝ)) '' Ioi 0 = ({0} : Set ℝ) := by
    ext value
    constructor
    · rintro ⟨_,_,rfl⟩
      exact mem_singleton 0
    · intro hv
      exact ⟨1,mem_Ioi.mpr (by norm_num),(mem_singleton_iff.mp hv).symm⟩
  have hPos : 0 < sInf ((fun _ : ℝ => (0 : ℝ)) '' Ioi 0) := (hz 0).2.1
  rw [hImage,csInf_singleton] at hPos
  exact (lt_irrefl (0 : ℝ)) hPos

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(),(1,1,1,0,1),(1,1,1,0,2),?_⟩
  change centeredProfile 1 1 1 0 1 ≠ centeredProfile 1 1 1 0 2
  norm_num [centeredProfile]

noncomputable def relativeProfileFamily :
    Registration arena (type_of% @sharp_relative_profile_stability) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_relative_profile_stability, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
noncomputable def relativeProfileAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_relative_profile_stability) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.RelativeProfileStability.sharp_relative_profile_stability.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.RelativeProfileStability.relativeProfileFamily
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨relativeProfileFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.RelativeProfileStability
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.RelativeProfileStability
