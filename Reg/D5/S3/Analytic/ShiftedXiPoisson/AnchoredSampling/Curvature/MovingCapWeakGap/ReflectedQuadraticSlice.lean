import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ReflectedQuadraticSlice
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Registration of the measure readout in the reflected quadratic slice bounds. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology MeasureTheory LeanInformationAudit
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ReflectedQuadraticSlice

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ReflectedQuadraticSlice

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Set ℝ)
    (fun _ => ENNReal)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ s => (volume : Measure ℝ) s) (fun e => nomatch e)

private noncomputable def constantReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private noncomputable def arena : Arena where
  signature := signature
  Law model :=
    let read := model.readout () ()
    ∀ {a d c t : ℝ}, 0 < d → 0 ≤ t →
      read (quadraticSliceDisagreement a d c t) ≤ ENNReal.ofReal (8*(|c|/d)*t) ∧
      ∀ b₀ : ℝ, c ≠ 0 → 0 < t → 0 < b₀ → d*b₀^2 = a →
        |c|/(10*d)*t ≤ b₀/2 → t*(3*b₀/2) ≤ 1/2 →
        ENNReal.ofReal (|c|/(5*d)*t) ≤ read (quadraticSliceDisagreement a d c t)

private theorem constant_rejected : ¬ arena.Law constantReadout := by
  intro law
  dsimp only [arena] at law
  have h := (law (a := 1) (d := 1) (c := 1) (t := 1/8) (by norm_num) (by norm_num)).2
    1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  change ENNReal.ofReal (|(1:ℝ)|/(5*1)*(1/8)) ≤ 0 at h
  exact (not_lt_of_ge h) (ENNReal.ofReal_pos.mpr (by norm_num))

private theorem dependent : ObservationalDependence signature actual := by
  intro i
  cases i
  refine ⟨(), Ioo (0:ℝ) 1, (∅ : Set ℝ), ?_⟩
  change (volume : Measure ℝ) (Ioo 0 1) ≠ volume ∅
  rw [Real.volume_Ioo, measure_empty]
  exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne'

noncomputable def family :
    Registration arena (type_of% @reflected_quadratic_slice_bounds) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@reflected_quadratic_slice_bounds, constantReadout, constant_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual constantReadout constant_rejected
  dependence := dependent

set_option linter.style.longLine false in
noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@reflected_quadratic_slice_bounds) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ReflectedQuadraticSlice.reflected_quadratic_slice_bounds.audit
  realizationName :=
    `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ReflectedQuadraticSlice.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ReflectedQuadraticSlice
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

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ReflectedQuadraticSlice
